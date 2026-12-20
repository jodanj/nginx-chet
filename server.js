'use strict';
/* The Chet - realtime server.
   Accounts and IP bans live in SQLite. Everything else (messages, polls, DMs,
   mutes, room membership) lives in RAM and is gone after a restart. */
const http = require('http');
const crypto = require('crypto');
const { WebSocketServer } = require('ws');
const Database = require('better-sqlite3');

const PORT = +process.env.PORT || 3000;
const HOST = process.env.HOST || '127.0.0.1'; // keep local: nginx is the public entry point
const KEEP = 20;                              // text messages kept in RAM per channel / room / DM
const MEMBER_LIMIT = 1000, STAFF_LIMIT = 2000, BIO_LIMIT = 200;
const RANK = { member: 0, admin: 1, owner: 2 };
const COLORS = ['default', 'red', 'orange', 'yellow', 'green', 'blue', 'purple', 'pink'];
const BOARDS = ['general', 'gaming', 'memes'];

/* ---------- database ---------- */
const db = new Database(process.env.DB_PATH || 'chet.db');
db.pragma('journal_mode = WAL');
db.exec(`
CREATE TABLE IF NOT EXISTS accounts(
  username TEXT PRIMARY KEY COLLATE NOCASE, salt TEXT NOT NULL, hash TEXT NOT NULL, token TEXT NOT NULL,
  role TEXT NOT NULL DEFAULT 'member', color TEXT NOT NULL DEFAULT 'default', bio TEXT NOT NULL DEFAULT '', created INTEGER NOT NULL);
CREATE TABLE IF NOT EXISTS ip_bans(ip TEXT PRIMARY KEY, banned_by TEXT, created INTEGER NOT NULL);`);
const q = {
  byName: db.prepare('SELECT * FROM accounts WHERE username = ?'),
  count: db.prepare('SELECT COUNT(*) AS c FROM accounts'),
  insert: db.prepare('INSERT INTO accounts(username, salt, hash, token, role, created) VALUES(?,?,?,?,?,?)'),
  setRole: db.prepare('UPDATE accounts SET role = ? WHERE username = ?'),
  setColor: db.prepare('UPDATE accounts SET color = ? WHERE username = ?'),
  setBio: db.prepare('UPDATE accounts SET bio = ? WHERE username = ?'),
  all: db.prepare('SELECT username, role FROM accounts ORDER BY created LIMIT 1000'),
  isBanned: db.prepare('SELECT 1 FROM ip_bans WHERE ip = ?'),
  ban: db.prepare('INSERT OR REPLACE INTO ip_bans(ip, banned_by, created) VALUES(?,?,?)'),
  unban: db.prepare('DELETE FROM ip_bans WHERE ip = ?'),
  bans: db.prepare('SELECT ip, banned_by, created FROM ip_bans ORDER BY created DESC')
};

const hash = (pw, salt) => crypto.scryptSync(pw, salt, 64);
function verify(row, pw) {
  const a = hash(pw, row.salt), b = Buffer.from(row.hash, 'hex');
  return a.length === b.length && crypto.timingSafeEqual(a, b);
}

/* ---------- in-memory state ---------- */
const clients = new Map();   // lowercase username -> ws (each ws has .u)
const logs = {};             // key -> last KEEP text messages
const authors = new Map();   // id -> { key, by } for image messages, so staff can still delete them
const muted = new Map();     // lowercase username -> expiry timestamp

const send = (ws, o) => { if (ws.readyState === 1) ws.send(JSON.stringify(o)); };
const to = (list, o) => { const s = JSON.stringify(o); for (const w of list) if (w.readyState === 1) w.send(s); };
const toast = (ws, message) => send(ws, { type: 'toast', message });

const allowed = (ws, key) =>
  BOARDS.includes(key) ||
  (key.startsWith('space:') && ws.u.spaces.has(key.slice(6))) ||
  (key.startsWith('dm:') && key.slice(3).split('|').includes(ws.u.lower));

function audience(key) {
  const all = [...clients.values()];
  if (BOARDS.includes(key)) return all;
  if (key.startsWith('space:')) return all.filter(c => c.u.spaces.has(key.slice(6)));
  return key.slice(3).split('|').map(n => clients.get(n)).filter(Boolean);
}

const roster = () => to([...clients.values()], {
  type: 'roster', users: [...clients.values()].map(c => ({ name: c.u.name, role: c.u.role, color: c.u.color }))
});

function spaceCount(code) {
  const a = audience('space:' + code);
  to(a, { type: 'spaceCount', code, n: a.length });
  if (!a.length) delete logs['space:' + code];
}

function sendBans(ws) {
  const now = Date.now();
  send(ws, {
    type: 'bans', bans: q.bans.all(),
    muted: [...muted].filter(([, t]) => t > now).map(([name, until]) => ({ name, until: Number.isFinite(until) ? until : 0 }))
  });
}

function deny(ws, message) {
  send(ws, { type: 'denied', message });
  if ((ws.fails = (ws.fails || 0) + 1) >= 8) ws.close();
}

/* ---------- message handlers ---------- */
const H = {
  open(ws, d) {
    if (ws.u) return;
    const name = String(d.name || '').trim(), pw = String(d.password || '');
    let row;
    if (d.mode === 'resume') {
      row = q.byName.get(name);
      if (!row || String(d.token) !== row.token) return deny(ws, 'Session expired. Please log in again.');
    } else if (d.mode === 'signup') {
      if (!/^[A-Za-z0-9_.-]{3,20}$/.test(name)) return deny(ws, 'Username must be 3-20 letters, numbers, _ . or -');
      if (pw.length < 6 || pw.length > 128) return deny(ws, 'Password must be 6-128 characters');
      if (q.byName.get(name)) return deny(ws, 'That username is taken');
      const salt = crypto.randomBytes(16).toString('hex');
      const role = q.count.get().c ? 'member' : 'owner'; // the very first account becomes the owner
      q.insert.run(name, salt, hash(pw, salt).toString('hex'), crypto.randomBytes(24).toString('hex'), role, Date.now());
      row = q.byName.get(name);
    } else {
      row = q.byName.get(name);
      if (!row || !verify(row, pw)) return deny(ws, 'Wrong username or password');
    }
    const lower = row.username.toLowerCase();
    const old = clients.get(lower);
    if (old) { clients.delete(lower); send(old, { type: 'kicked' }); old.close(4000); }
    ws.u = { name: row.username, lower, role: row.role, color: row.color, ip: ws.ip, spaces: new Set() };
    clients.set(lower, ws);
    const dms = Object.keys(logs)
      .filter(k => k.startsWith('dm:') && k.slice(3).split('|').includes(lower))
      .map(k => (q.byName.get(k.slice(3).split('|').find(p => p !== lower)) || {}).username)
      .filter(Boolean);
    send(ws, { type: 'ready', name: row.username, role: row.role, color: row.color, token: row.token, dms });
    roster();
  },

  log(ws, d) {
    const key = String(d.key || '');
    if (allowed(ws, key)) send(ws, { type: 'log', key, items: logs[key] || [] });
  },

  msg(ws, d) {
    const u = ws.u, key = String(d.key || '');
    if (!allowed(ws, key)) return;
    if (key.startsWith('dm:')) {
      const parts = key.slice(3).split('|'), other = parts.find(p => p !== u.lower);
      if (parts.length !== 2 || !other || !q.byName.get(other)) return;
    }
    if ((muted.get(u.lower) || 0) > Date.now()) return toast(ws, 'You are muted.');
    const body = String(d.body || '').trim();
    if (body.length > (u.role === 'member' ? MEMBER_LIMIT : STAFF_LIMIT)) return toast(ws, 'Message is too long.');
    const media = typeof d.media === 'string' && d.media.length <= 1000000 &&
      /^data:image\/(png|jpe?g|gif|webp);base64,[A-Za-z0-9+/=]+$/.test(d.media) ? d.media : undefined;
    let poll;
    if (d.poll && typeof d.poll === 'object') {
      const question = String(d.poll.question || '').trim().slice(0, 200);
      const opts = [...new Set((Array.isArray(d.poll.options) ? d.poll.options : []).map(o => String(o).trim().slice(0, 80)).filter(Boolean))].slice(0, 10);
      if (!question || opts.length < 2) return;
      poll = { question, multi: !!d.poll.multi, closed: false, options: opts.map(text => ({ text, votes: [] })) };
    }
    if (!body && !media && !poll) return;

    const m = { id: crypto.randomBytes(6).toString('hex'), key, by: u.name, role: u.role, color: u.color, ts: Date.now(), body, media, poll };
    if (media) {
      authors.set(m.id, { key, by: u.name });
      if (authors.size > 500) authors.delete(authors.keys().next().value);
    } else {
      const log = (logs[key] = logs[key] || []);
      log.push(m);
      if (log.length > KEEP) log.shift();
    }
    to(audience(key), { type: 'msg', item: m });
  },

  del(ws, d) {
    const u = ws.u, key = String(d.key || '');
    if (!allowed(ws, key)) return;
    const log = logs[key] || [], i = log.findIndex(m => m.id === d.id);
    let by = i >= 0 ? log[i].by : null;
    if (!by) { const a = authors.get(d.id); if (a && a.key === key) by = a.by; }
    if (!by) return;
    if (by.toLowerCase() !== u.lower) {
      const row = q.byName.get(by);
      if (key.startsWith('dm:') || RANK[u.role] <= (row ? RANK[row.role] : 0)) return toast(ws, "You can't delete that message.");
    }
    if (i >= 0) log.splice(i, 1);
    authors.delete(d.id);
    to(audience(key), { type: 'gone', key, id: d.id });
  },

  vote(ws, d) {
    const key = String(d.key || '');
    if (!allowed(ws, key)) return;
    const m = (logs[key] || []).find(x => x.id === d.id);
    if (!m || !m.poll || m.poll.closed) return;
    const o = m.poll.options[d.option];
    if (!o) return;
    const n = ws.u.name, had = o.votes.includes(n);
    if (m.poll.multi) o.votes = had ? o.votes.filter(v => v !== n) : [...o.votes, n];
    else { m.poll.options.forEach(x => { x.votes = x.votes.filter(v => v !== n); }); if (!had) o.votes.push(n); }
    to(audience(key), { type: 'poll', key, id: m.id, poll: m.poll });
  },

  closePoll(ws, d) {
    const key = String(d.key || '');
    if (!allowed(ws, key)) return;
    const m = (logs[key] || []).find(x => x.id === d.id);
    if (!m || !m.poll) return;
    if (m.by !== ws.u.name && !(RANK[ws.u.role] > 0 && !key.startsWith('dm:'))) return;
    m.poll.closed = true;
    to(audience(key), { type: 'poll', key, id: m.id, poll: m.poll });
  },

  enterSpace(ws, d) {
    const code = String(d.code || '').toLowerCase();
    if (!/^[a-z0-9-]{3,20}$/.test(code)) return toast(ws, 'Room codes use 3-20 letters, numbers or dashes.');
    if (!ws.u.spaces.has(code) && ws.u.spaces.size >= 10) return toast(ws, 'You can join up to 10 rooms.');
    ws.u.spaces.add(code);
    send(ws, { type: 'spaceIn', code, restore: !!d.restore });
    spaceCount(code);
  },

  exitSpace(ws, d) {
    const code = String(d.code || '').toLowerCase();
    if (ws.u.spaces.delete(code)) spaceCount(code);
  },

  getProfile(ws, d) {
    const r = q.byName.get(String(d.name || ''));
    send(ws, r
      ? { type: 'profile', name: r.username, role: r.role, color: r.color, bio: r.bio, created: r.created, online: clients.has(r.username.toLowerCase()) }
      : { type: 'profile', missing: true });
  },

  setBio(ws, d) {
    q.setBio.run(String(d.bio || '').slice(0, BIO_LIMIT), ws.u.name);
    H.getProfile(ws, { name: ws.u.name });
  },

  setColor(ws, d) {
    if (!COLORS.includes(d.color)) return;
    q.setColor.run(d.color, ws.u.name);
    ws.u.color = d.color;
    H.getProfile(ws, { name: ws.u.name });
    roster();
  },

  /* ----- moderation (admins and owners) ----- */
  mod(ws, d) {
    const u = ws.u;
    if (RANK[u.role] < 1) return;
    if (d.action === 'unban') { q.unban.run(String(d.ip || '')); return sendBans(ws); }
    if (d.action === 'unmute') { muted.delete(String(d.target || '').toLowerCase()); return sendBans(ws); }

    const row = q.byName.get(String(d.target || ''));
    if (!row) return toast(ws, 'No such account.');
    if (RANK[u.role] <= RANK[row.role]) return toast(ws, "You can't moderate that account.");
    const c = clients.get(row.username.toLowerCase());

    if (d.action === 'mute') {
      const min = Math.min(Math.max(+d.minutes || 0, 0), 525600);
      muted.set(row.username.toLowerCase(), min ? Date.now() + min * 60000 : Infinity);
      if (c) toast(c, min ? `You were muted for ${min} minute(s).` : 'You were muted.');
      toast(ws, `${row.username} muted.`);
    } else if (d.action === 'ban') {
      if (!c) return toast(ws, 'That user must be online to IP ban them.');
      const ip = c.u.ip, same = [...clients.values()].filter(x => x.u.ip === ip);
      if (same.some(x => RANK[x.u.role] >= RANK[u.role])) return toast(ws, 'A protected account shares that IP address.');
      q.ban.run(ip, u.name, Date.now());
      for (const x of same) { send(x, { type: 'barred' }); x.close(); }
      toast(ws, `${row.username} was IP banned.`);
    }
  },

  ctlList(ws) { if (RANK[ws.u.role] >= 1) sendBans(ws); },

  accts(ws) { if (ws.u.role === 'owner') send(ws, { type: 'accts', list: q.all.all() }); },

  setRole(ws, d) {
    if (ws.u.role !== 'owner') return;
    const row = q.byName.get(String(d.target || ''));
    if (!row || row.role === 'owner' || !['member', 'admin'].includes(d.role)) return;
    q.setRole.run(d.role, row.username);
    const c = clients.get(row.username.toLowerCase());
    if (c) { c.u.role = d.role; send(c, { type: 'role', role: d.role, message: `Your role is now ${d.role}.` }); roster(); }
    H.accts(ws);
  }
};

/* ---------- server ---------- */
const server = http.createServer((req, res) => { res.writeHead(200); res.end('ok'); });
const wss = new WebSocketServer({ server, path: '/s', maxPayload: 2 * 1024 * 1024 });

wss.on('connection', (ws, req) => {
  ws.ip = (req.headers['x-forwarded-for'] || '').split(',')[0].trim() || req.socket.remoteAddress;
  ws.n = 0;
  if (q.isBanned.get(ws.ip)) { send(ws, { type: 'barred' }); return ws.close(); }

  ws.on('message', raw => {
    const s = raw.toString();
    if (s === 'ping') return ws.send('pong');
    if (++ws.n > 40) return;                         // flood guard: 40 messages / 10 s
    let d;
    try { d = JSON.parse(s); } catch { return; }
    if (!d || !Object.hasOwn(H, d.type) || (!ws.u && d.type !== 'open')) return;
    try { H[d.type](ws, d); } catch (e) { console.error(e); }
  });

  ws.on('close', () => {
    if (!ws.u) return;
    if (clients.get(ws.u.lower) === ws) { clients.delete(ws.u.lower); roster(); }
    for (const code of ws.u.spaces) spaceCount(code);
  });
});

setInterval(() => {
  const now = Date.now();
  for (const w of wss.clients) w.n = 0;
  for (const [k, t] of muted) if (t <= now) muted.delete(k);
}, 10000);

server.listen(PORT, HOST, () => console.log(`The Chet listening on ${HOST}:${PORT}`));
