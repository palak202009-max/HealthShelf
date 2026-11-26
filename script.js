/* HealthShelf – secure personal health document organizer
   Accounts: localStorage | Documents: IndexedDB (files encrypted with AES-256-GCM) | No server needed. */
'use strict';

const CATS = { 'Prescription': '#0b6e6e', 'Lab report': '#3a6ea5', 'Imaging': '#7a5ba6', 'Insurance': '#b7791f', 'Vaccination': '#2f855a', 'Bill': '#b83280', 'Other': '#64748b' };
const MAX_MB = 10;
const $ = s => document.querySelector(s);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));

/* ================= Storage (works even if the browser blocks it) ================= */
const mem = {};
const ls = {
  get(k, d) { try { const v = localStorage.getItem(k); if (v !== null) return JSON.parse(v); } catch { } return k in mem ? mem[k] : d; },
  set(k, v) { mem[k] = v; try { localStorage.setItem(k, JSON.stringify(v)); } catch { } },
  del(k) { delete mem[k]; try { localStorage.removeItem(k); } catch { } }
};
let idb = null; const memDocs = new Map();
function openDB() {
  return new Promise(res => {
    const t = setTimeout(() => res(null), 2500);
    try {
      const r = indexedDB.open('healthshelf', 1);
      r.onupgradeneeded = () => r.result.createObjectStore('docs', { keyPath: 'id' });
      r.onsuccess = () => { clearTimeout(t); res(r.result); };
      r.onerror = r.onblocked = () => { clearTimeout(t); res(null); };
    } catch { clearTimeout(t); res(null); }
  });
}
const tx = (mode, fn) => new Promise((res, rej) => {
  const t = idb.transaction('docs', mode), r = fn(t.objectStore('docs'));
  t.oncomplete = () => res(r.result); t.onerror = t.onabort = () => rej(t.error);
});
const dbAll = () => idb ? tx('readonly', s => s.getAll()) : Promise.resolve([...memDocs.values()]);
const dbPut = r => idb ? tx('readwrite', s => s.put(r)) : (memDocs.set(r.id, r), Promise.resolve());
const dbDel = id => idb ? tx('readwrite', s => s.delete(id)) : (memDocs.delete(id), Promise.resolve());

/* ================= Crypto (AES-256-GCM, with a safe fallback) ================= */
const te = new TextEncoder();
const hasSubtle = !!(window.crypto && crypto.subtle);
const b64 = u => { const a = new Uint8Array(u); let s = ''; for (let i = 0; i < a.length; i += 8192) s += String.fromCharCode(...a.subarray(i, i + 8192)); return btoa(s); };
const unb64 = s => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const rnd = n => crypto.getRandomValues(new Uint8Array(n));
const uid = () => (crypto.randomUUID ? crypto.randomUUID() : Date.now().toString(36) + Math.random().toString(36).slice(2));
const sha256 = (() => {   // plain-JS SHA-256, used only when the browser has no Web Crypto
  const K = [], H0 = [];
  for (let n = 2, c = 0; c < 64; n++) {
    let p = true; for (let i = 2; i * i <= n; i++) if (n % i === 0) { p = false; break; }
    if (p) { if (c < 8) H0.push((Math.pow(n, .5) * 4294967296) | 0); K.push((Math.pow(n, 1 / 3) * 4294967296) | 0); c++; }
  }
  const rr = (x, n) => (x >>> n) | (x << (32 - n));
  return msg => {
    const m = te.encode(msg), l = m.length, pad = new Uint8Array(((l + 9 + 63) >> 6) << 6);
    pad.set(m); pad[l] = 128; new DataView(pad.buffer).setUint32(pad.length - 4, l * 8);
    const H = H0.slice(), w = new Int32Array(64);
    for (let o = 0; o < pad.length; o += 64) {
      const dv = new DataView(pad.buffer, o, 64);
      for (let i = 0; i < 16; i++) w[i] = dv.getUint32(i * 4);
      for (let i = 16; i < 64; i++) { const a = w[i - 15], d = w[i - 2]; w[i] = (w[i - 16] + (rr(a, 7) ^ rr(a, 18) ^ (a >>> 3)) + w[i - 7] + (rr(d, 17) ^ rr(d, 19) ^ (d >>> 10))) | 0; }
      let [a, b, c, d, e, f, g, h] = H;
      for (let i = 0; i < 64; i++) {
        const t1 = (h + (rr(e, 6) ^ rr(e, 11) ^ rr(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i]) | 0;
        const t2 = ((rr(a, 2) ^ rr(a, 13) ^ rr(a, 22)) + ((a & b) ^ (a & c) ^ (b & c))) | 0;
        h = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b; b = a; a = (t1 + t2) | 0;
      }
      [a, b, c, d, e, f, g, h].forEach((v, i) => H[i] = (H[i] + v) | 0);
    }
    return H.map(x => (x >>> 0).toString(16).padStart(8, '0')).join('');
  };
})();
/* One PBKDF2 run gives 64 bytes: the first half checks the password, the second half is the AES key. */
async function derive(pw, saltB64, mode) {
  if (mode === 'sha' || !hasSubtle) { let h = saltB64 + pw; for (let i = 0; i < 4000; i++) h = sha256(h + pw); return { check: h, key: null }; }
  const k = await crypto.subtle.importKey('raw', te.encode(pw), 'PBKDF2', false, ['deriveBits']);
  const bits = new Uint8Array(await crypto.subtle.deriveBits({ name: 'PBKDF2', salt: unb64(saltB64), iterations: 200000, hash: 'SHA-256' }, k, 512));
  return { check: b64(bits.slice(0, 32)), key: await crypto.subtle.importKey('raw', bits.slice(32), 'AES-GCM', false, ['encrypt', 'decrypt']) };
}
async function encrypt(buf, key = aesKey) {
  if (!key) return { enc: buf, iv: null };
  const iv = rnd(12); return { iv, enc: await crypto.subtle.encrypt({ name: 'AES-GCM', iv }, key, buf) };
}
async function decryptBuf(d, key = aesKey) { return d.iv ? crypto.subtle.decrypt({ name: 'AES-GCM', iv: d.iv }, key, d.enc) : d.enc; }
const getBlob = async d => new Blob([await decryptBuf(d)], { type: d.type });

/* ================= State ================= */
let user = null, aesKey = null, docs = [], members = [], editId = null, pickedFile = null, objUrl = null, shareId = null, idleT = null, tab = 'login', profile = null, tmpPhoto;
let fails = ls.get('hs_lock', { n: 0, until: 0 });
const S = { view: 'dashboard', cat: 'all', q: '', sort: 'new', member: 'all', prov: 'all', fav: false };
const users = () => ls.get('hs_users', []);
const TITLES = { dashboard: 'Dashboard', documents: 'Documents', shared: 'Shared documents', reminders: 'Reminders', family: 'Family', profile: 'My profile', settings: 'Settings' };

/* ================= Helpers ================= */
const fmtSize = b => !b ? '0 KB' : b < 1048576 ? Math.max(1, Math.round(b / 1024)) + ' KB' : (b / 1048576).toFixed(1) + ' MB';
const fmtDate = d => d ? new Date(d + 'T00:00').toLocaleDateString('en-IN', { day: 'numeric', month: 'short', year: 'numeric' }) : '';
const daysLeft = d => Math.ceil((new Date(d + 'T00:00') - new Date().setHours(0, 0, 0, 0)) / 864e5);
const isDue = d => d.expiry && daysLeft(d.expiry) <= (d.remind || 30);
function toast(msg) { const t = $('#toast'); t.textContent = msg; t.classList.add('show'); clearTimeout(toast.id); toast.id = setTimeout(() => t.classList.remove('show'), 2400); }
function saveBlob(blob, name) {
  const a = document.createElement('a'), u = URL.createObjectURL(blob);
  a.href = u; a.download = name; document.body.appendChild(a); a.click(); a.remove(); setTimeout(() => URL.revokeObjectURL(u), 1500);
}
function ask(msg, ok = 'Delete') {
  return new Promise(res => {
    $('#askMsg').textContent = msg; $('#askOk').textContent = ok;
    const d = $('#askDlg'); d.returnValue = ''; d.onclose = () => res(d.returnValue === 'ok'); d.showModal();
  });
}
function expiryChip(d) {
  if (!d.expiry) return '';
  const n = daysLeft(d.expiry);
  if (n < 0) return '<span class="chip bad">Expired</span>';
  if (n <= (d.remind || 30)) return `<span class="chip warn">Expires in ${n} day${n === 1 ? '' : 's'}</span>`;
  return `<span class="chip">Valid till ${fmtDate(d.expiry)}</span>`;
}
const shareState = d => { const s = d.share || {}; return !s.on ? 'private' : (s.until && daysLeft(s.until) < 0 ? 'ended' : 'on'); };
function shareChip(d) {
  const st = shareState(d), s = d.share || {};
  return st === 'ended' ? '<span class="chip bad">Sharing ended</span>' : st === 'on' ? `<span class="chip ok">Shared · ${s.dl ? 'download allowed' : 'view only'}</span>` : '<span class="chip">Private</span>';
}

/* ================= Login / create account ================= */
function showTab(t) {
  tab = t; const su = t === 'signup';
  $('#tabLogin').setAttribute('aria-selected', !su); $('#tabSignup').setAttribute('aria-selected', su);
  $('#loginForm').hidden = su; $('#signupForm').hidden = !su;
  $('#loginErr').textContent = $('#signupErr').textContent = '';
  ($(su ? '#sName' : '#lEmail')).focus();
}
function strength(p) { return (p.length >= 8) + (p.length >= 12) + (/[A-Z]/.test(p) && /[a-z]/.test(p)) + /\d/.test(p) + /[^A-Za-z0-9]/.test(p); }
function meter() {
  const s = strength($('#sPass').value), bar = $('#meterBar');
  bar.style.width = s * 20 + '%'; bar.style.background = s < 3 ? 'var(--bad)' : s < 4 ? '#d99a00' : 'var(--ok)';
  $('#meterTxt').textContent = !$('#sPass').value ? 'Use 8+ characters with letters and numbers' : s < 3 ? 'Weak' : s < 4 ? 'Okay' : 'Strong';
}
const pwOk = p => p.length >= 8 && /[A-Za-z]/.test(p) && /\d/.test(p);

async function signup(e) {
  e.preventDefault(); const err = m => ($('#signupErr').textContent = m);
  const name = $('#sName').value.trim(), email = $('#sEmail').value.trim().toLowerCase(), pw = $('#sPass').value;
  if (!name) return err('Enter your name.');
  if (!/^\S+@\S+\.\S+$/.test(email)) return err('Enter a valid email address.');
  if (!pwOk(pw)) return err('Password needs 8 or more characters, with letters and numbers.');
  if (pw !== $('#sConf').value) return err('Passwords do not match.');
  if (users().some(u => u.email === email)) return err('This email already has an account. Log in instead.');
  err(''); const btn = $('#signupBtn'); btn.disabled = true; btn.textContent = 'Creating account…';
  try {
    const salt = b64(rnd(16)), mode = hasSubtle ? 'aes' : 'sha', { check, key } = await derive(pw, salt, mode);
    const u = { id: uid(), name, email, salt, hash: check, mode };
    ls.set('hs_users', [...users(), u]);
    await enter(u, key);
  } catch (x) { err('Could not create the account: ' + x.message); }
  btn.disabled = false; btn.textContent = 'Create account';
}
async function login(e) {
  e.preventDefault(); const err = m => ($('#loginErr').textContent = m);
  const email = $('#lEmail').value.trim().toLowerCase(), pw = $('#lPass').value;
  if (!email || !pw) return err('Enter your email and password.');
  if (Date.now() < fails.until) return err(`Too many attempts. Try again in ${Math.ceil((fails.until - Date.now()) / 1000)} seconds.`);
  err(''); const btn = $('#loginBtn'); btn.disabled = true; btn.textContent = 'Checking…';
  try {
    const u = users().find(x => x.email === email), r = u && await derive(pw, u.salt, u.mode);
    if (!u || r.check !== u.hash) {
      fails.n++; if (fails.n >= 5) fails = { n: 0, until: Date.now() + 60000 };
      ls.set('hs_lock', fails);
      err(!u ? 'No account found with this email. Create one first.' : 'Incorrect password.');
    } else { fails = { n: 0, until: 0 }; ls.set('hs_lock', fails); await enter(u, r.key); }
  } catch (x) { err('Could not log in: ' + x.message); }
  btn.disabled = false; btn.textContent = 'Log in';
}
async function enter(u, key) {
  user = u; aesKey = key; Object.assign(S, { cat: 'all', q: '', member: 'all', prov: 'all', fav: false, sort: 'new' });
  members = ls.get('hs_members_' + u.id, [u.name.split(' ')[0]]);
  $('#search').value = ''; $('#favOnly').checked = false; $('#sortSel').value = 'new';
  $('#loginForm').reset(); $('#signupForm').reset(); meter();
  docs = (await dbAll()).filter(d => d.owner === u.id);
  profile = await loadProfile(u); resetIdle();
  if (!profile || !profile.done) showOnboarding(); else openApp();
}
function openApp() {
  $('#auth').hidden = true; $('#onboard').hidden = true; $('#app').hidden = false;
  $('#setMail').textContent = user.email;
  $('#setSec').textContent = user.mode === 'aes' && aesKey ? 'Files and profile details are encrypted with AES-256 before they are saved.' : 'Encryption is not available in this browser context, so data is saved without it. Open the app through localhost or https to turn it on.';
  $('#setStore').textContent = idb ? 'Saved in this browser on this device.' : 'Browser storage is blocked here, so documents last only until you close this tab.';
  $('#lockSel').value = String(ls.get('hs_lock_min', 5));
  updateUser(); go('dashboard');
  try { if (window.Notification && Notification.permission === 'granted') { const n = docs.filter(isDue).length; if (n) new Notification('HealthShelf', { body: `${n} document${n > 1 ? 's' : ''} expiring or expired.` }); } } catch { }
}
function logout(msg) {
  user = null; aesKey = null; docs = []; clearTimeout(idleT);
  document.querySelectorAll('dialog[open]').forEach(d => d.close());
  $('#app').hidden = true; $('#onboard').hidden = true; $('#auth').hidden = false; profile = null; showTab('login');
  $('#loginErr').textContent = typeof msg === 'string' ? msg : '';
}
function resetIdle() { clearTimeout(idleT); if (user) idleT = setTimeout(() => logout('You were logged out after a period of inactivity.'), ls.get('hs_lock_min', 5) * 60000); }

/* ================= Navigation + rendering ================= */
function go(view) {
  S.view = view; $('#viewTitle').textContent = TITLES[view];
  document.querySelectorAll('.view').forEach(v => v.hidden = v.id !== 'v-' + view);
  document.querySelectorAll('#nav button').forEach(b => b.dataset.view === view ? b.setAttribute('aria-current', 'page') : b.removeAttribute('aria-current'));
  render(); window.scrollTo(0, 0);
}
function render() {
  if (!user) return;
  const due = docs.filter(isDue), shared = docs.filter(d => shareState(d) !== 'private');
  $('#nDocs').textContent = docs.length || ''; $('#nShared').textContent = shared.length || ''; $('#nRem').textContent = due.length || ''; $('#nFam').textContent = members.length;
  $('#banner').hidden = !due.length || S.view === 'reminders';
  $('#banner').innerHTML = due.length ? '<strong>Reminder:</strong> ' + due.slice(0, 4).map(d => `${esc(d.title)} (${daysLeft(d.expiry) < 0 ? 'expired' : daysLeft(d.expiry) + ' days left'})`).join(', ') + (due.length > 4 ? ` and ${due.length - 4} more` : '') + ' <button class="link" data-view="reminders">See all</button>' : '';
  fillSelects();
  ({ dashboard: rDashboard, documents: rDocs, shared: rShared, reminders: rReminders, family: rFamily, profile: rProfile, settings() { } })[S.view]();
}
function fillSelects() {
  const opts = (arr, cur) => arr.map(([v, t]) => `<option value="${esc(v)}"${v === cur ? ' selected' : ''}>${esc(t)}</option>`).join('');
  $('#fCatSel').innerHTML = opts([['all', 'All categories'], ...Object.keys(CATS).map(c => [c, c])], S.cat);
  $('#fPerson').innerHTML = opts([['all', 'Everyone'], ...members.map(m => [m, m])], S.member);
  const provs = [...new Set(docs.map(d => d.doctor).filter(Boolean))].sort();
  $('#fProv').innerHTML = opts([['all', 'All providers'], ...provs.map(p => [p, p])], S.prov);
  $('#fCat').innerHTML = Object.keys(CATS).map(c => `<option>${c}</option>`).join('');
  $('#fMember').innerHTML = members.map(m => `<option>${esc(m)}</option>`).join('');
}

function rDashboard() {
  const h = new Date().getHours(), greet = h < 12 ? 'Good morning' : h < 17 ? 'Good afternoon' : 'Good evening';
  const due = docs.filter(isDue).sort((a, b) => a.expiry.localeCompare(b.expiry));
  const shared = docs.filter(d => shareState(d) === 'on').length, bytes = docs.reduce((s, d) => s + d.size, 0);
  const recent = [...docs].sort((a, b) => b.added - a.added).slice(0, 5);
  const counts = Object.keys(CATS).map(c => [c, docs.filter(d => d.category === c).length]), max = Math.max(1, ...counts.map(c => c[1]));
  const row = d => `<div class="rowitem" data-id="${d.id}"><i class="dot" style="--c:${CATS[d.category]}"></i>
    <div class="grow"><strong>${esc(d.title)}</strong><small>${esc(d.category)} · ${esc(d.member)} · ${fmtDate(d.date)}</small></div>${expiryChip(d)}<button class="btn ghost sm" data-act="view">View</button></div>`;
  $('#v-dashboard').innerHTML = `
    <p class="greet">${greet}, ${esc(user.name.split(' ')[0])}. Here is your shelf at a glance.</p>
    <div class="stats">
      <button class="stat" data-view="documents"><strong>${docs.length}</strong><span>Documents</span></button>
      <button class="stat ${due.length ? 'hot' : ''}" data-view="reminders"><strong>${due.length}</strong><span>Expiring or expired</span></button>
      <button class="stat" data-view="shared"><strong>${shared}</strong><span>Shared now</span></button>
      <button class="stat" data-view="family"><strong>${members.length}</strong><span>People</span></button>
      <div class="stat"><strong>${fmtSize(bytes)}</strong><span>Space used</span></div>
    </div>
    <div class="cols">
      ${medId()}
      <div class="panel-card"><h2>Needs attention</h2><div class="rows">${due.length ? due.slice(0, 5).map(row).join('') : '<p class="hint">Nothing is expiring soon.</p>'}</div></div>
      <div class="panel-card"><h2>Recently added</h2><div class="rows">${recent.length ? recent.map(row).join('') : '<p class="hint">No documents yet. Add your first one.</p>'}</div></div>
      <div class="panel-card"><h2>By category</h2>${counts.map(([c, n]) => `<button class="bar" data-cat="${c}" style="--c:${CATS[c]}"><b style="font-weight:400">${c}</b><span><i style="width:${n / max * 100}%"></i></span><em>${n}</em></button>`).join('')}</div>
      <div class="panel-card"><h2>Quick actions</h2><div class="quick">
        <button class="btn" data-quick="add">Add document</button><button class="btn ghost" data-quick="person">Add family member</button>
        <button class="btn ghost" data-view="reminders">Review reminders</button></div></div>
    </div>`;
}
function visible() {
  const q = S.q.toLowerCase();
  return docs.filter(d => (S.member === 'all' || d.member === S.member) && (S.cat === 'all' || d.category === S.cat) && (S.prov === 'all' || d.doctor === S.prov) && (!S.fav || d.fav)
    && (!q || [d.title, d.doctor, d.notes, d.category, d.member, d.tags.join(' ')].join(' ').toLowerCase().includes(q)))
    .sort((a, b) => S.sort === 'title' ? a.title.localeCompare(b.title) : S.sort === 'old' ? a.date.localeCompare(b.date) : b.date.localeCompare(a.date));
}
const card = d => `<article class="doc" style="--c:${CATS[d.category]}" data-id="${d.id}">
  <button class="star ${d.fav ? 'on' : ''}" data-act="fav" aria-label="${d.fav ? 'Remove star' : 'Star this document'}" aria-pressed="${!!d.fav}">${d.fav ? '★' : '☆'}</button>
  <h3>${esc(d.title)}</h3>
  <div class="meta">${esc(d.category)} · ${esc(d.member)} · ${fmtDate(d.date)}${d.doctor ? '<br>' + esc(d.doctor) : ''}</div>
  <div class="chips">${expiryChip(d)}${shareChip(d)}${d.tags.map(t => `<span class="chip">${esc(t)}</span>`).join('')}</div>
  <div class="meta">${esc(d.fileName)} · ${fmtSize(d.size)}</div>
  <div class="actions"><button class="btn sm" data-act="view">View</button><button class="btn ghost sm" data-act="download">Download</button>
    <button class="btn ghost sm" data-act="share">Share</button><button class="btn ghost sm" data-act="edit">Edit</button><button class="btn ghost sm danger" data-act="delete">Delete</button></div></article>`;
function rDocs() {
  const list = visible();
  $('#grid').innerHTML = list.length ? list.map(card).join('') : docs.length
    ? '<div class="empty"><h3>No matching documents</h3>Try a different search or filter.</div>'
    : '<div class="empty"><h3>Your shelf is empty</h3>Add your first prescription, lab report or insurance paper with the Add document button.</div>';
}
function rShared() {
  const list = docs.filter(d => shareState(d) !== 'private');
  $('#v-shared').innerHTML = `<p class="greet">Documents you have allowed to be shared. Everything else stays private.</p><div class="panel-card"><div class="rows">${list.length ? list.map(d => `
    <div class="rowitem" data-id="${d.id}"><i class="dot" style="--c:${CATS[d.category]}"></i>
    <div class="grow"><strong>${esc(d.title)}</strong><small>${esc(d.member)} · ${d.share.until ? 'Sharing stops ' + fmtDate(d.share.until) : 'No end date'}</small></div>${shareChip(d)}
    <button class="btn ghost sm" data-act="share">Settings</button><button class="btn ghost sm" data-act="unshare">Stop sharing</button></div>`).join('') : '<p class="hint">Nothing is shared. Open a document and choose Share to set sharing controls.</p>'}</div></div>`;
}
function rReminders() {
  const withExp = docs.filter(d => d.expiry).sort((a, b) => a.expiry.localeCompare(b.expiry));
  const grp = (title, arr) => arr.length ? `<div class="panel-card"><h2>${title}</h2><div class="rows">${arr.map(d => `
    <div class="rowitem" data-id="${d.id}"><i class="dot" style="--c:${CATS[d.category]}"></i>
    <div class="grow"><strong>${esc(d.title)}</strong><small>${esc(d.member)} · valid until ${fmtDate(d.expiry)} · reminder ${d.remind || 30} days before</small></div>${expiryChip(d)}
    <button class="btn ghost sm" data-act="view">View</button><button class="btn ghost sm" data-act="edit">Update dates</button></div>`).join('')}</div></div>` : '';
  const exp = withExp.filter(d => daysLeft(d.expiry) < 0), soon = withExp.filter(d => daysLeft(d.expiry) >= 0 && isDue(d)), later = withExp.filter(d => !isDue(d));
  $('#v-reminders').innerHTML = (withExp.length ? '' : '<div class="empty">No expiry dates yet. Add a "Valid until" date to a document and it will show up here.</div>')
    + grp('Expired', exp) + grp('Due soon', soon) + grp('Upcoming', later);
}
function rFamily() {
  $('#v-family').innerHTML = `<p class="greet">Keep records for everyone you look after in one account.</p><div class="panel-card"><div class="rows">${members.map(m => {
    const n = docs.filter(d => d.member === m).length;
    return `<div class="rowitem"><span class="avatar">${esc(m[0].toUpperCase())}</span><div class="grow"><strong>${esc(m)}</strong><small>${n} document${n === 1 ? '' : 's'}</small></div>
      <button class="btn ghost sm" data-fam="${esc(m)}">View documents</button><button class="btn ghost sm danger" data-rm="${esc(m)}">Remove</button></div>`;
  }).join('')}</div></div><button class="btn" data-quick="person">Add family member</button>`;
}

/* ================= Add / edit document ================= */
function openForm(d) {
  editId = d ? d.id : null; pickedFile = null; $('#docForm').reset(); $('#formErr').textContent = '';
  $('#formTitle').textContent = d ? 'Edit document' : 'Add document';
  $('#fileLabel').textContent = d ? `Current file: ${d.fileName} (choose another to replace)` : 'Drop a PDF or image here, or click to choose';
  $('#fDate').value = d ? d.date : new Date().toISOString().slice(0, 10);
  $('#fMember').value = d ? d.member : (S.member !== 'all' ? S.member : members[0]);
  if (d) { $('#fTitle').value = d.title; $('#fCat').value = d.category; $('#fDoctor').value = d.doctor; $('#fExpiry').value = d.expiry; $('#fRemind').value = d.remind || 30; $('#fTags').value = d.tags.join(', '); $('#fNotes').value = d.notes; }
  $('#formDlg').showModal();
}
function pick(f) {
  if (!f) return;
  if (!(f.type === 'application/pdf' || f.type.startsWith('image/'))) return ($('#formErr').textContent = 'Only PDF or image files are supported.');
  if (f.size > MAX_MB * 1048576) return ($('#formErr').textContent = `File is larger than ${MAX_MB} MB.`);
  $('#formErr').textContent = ''; pickedFile = f; $('#fileLabel').textContent = `${f.name} · ${fmtSize(f.size)}`;
  if (!$('#fTitle').value) $('#fTitle').value = f.name.replace(/\.[^.]+$/, '');
}
async function saveDoc(e) {
  e.preventDefault(); const err = m => ($('#formErr').textContent = m), old = docs.find(d => d.id === editId);
  if (!$('#fTitle').value.trim()) return err('Give the document a title.');
  if (!$('#fDate').value) return err('Choose the document date.');
  if (!pickedFile && !old) return err('Attach a PDF or an image.');
  if ($('#fExpiry').value && $('#fExpiry').value < $('#fDate').value) return err('"Valid until" cannot be before the document date.');
  try {
    let enc = old && old.enc, iv = old && old.iv;
    if (pickedFile) ({ enc, iv } = await encrypt(await pickedFile.arrayBuffer()));
    const rec = {
      id: old ? old.id : uid(), owner: user.id, title: $('#fTitle').value.trim(), category: $('#fCat').value, member: $('#fMember').value,
      date: $('#fDate').value, doctor: $('#fDoctor').value.trim(), expiry: $('#fExpiry').value, remind: +$('#fRemind').value,
      tags: $('#fTags').value.split(',').map(t => t.trim()).filter(Boolean), notes: $('#fNotes').value.trim(),
      enc, iv, fileName: pickedFile ? pickedFile.name : old.fileName, size: pickedFile ? pickedFile.size : old.size, type: pickedFile ? pickedFile.type : old.type,
      share: old ? old.share : { on: false, dl: false, until: '' }, fav: old ? !!old.fav : false, added: old ? old.added : Date.now()
    };
    await dbPut(rec); docs = [...docs.filter(d => d.id !== rec.id), rec];
    $('#formDlg').close(); toast(old ? 'Changes saved' : 'Document saved'); render();
  } catch { err('Could not save. Your browser storage may be full.'); }
}

/* ================= Document actions ================= */
async function viewDoc(d) {
  if (objUrl) URL.revokeObjectURL(objUrl);
  objUrl = URL.createObjectURL(await getBlob(d));
  const pv = d.type === 'application/pdf' ? `<iframe class="preview" src="${objUrl}" title="${esc(d.title)}"></iframe>` : `<img class="preview" src="${objUrl}" alt="${esc(d.title)}">`;
  $('#viewBody').innerHTML = `<h2>${esc(d.title)}</h2>${pv}<dl class="detail">
    <dt>Category</dt><dd>${esc(d.category)}</dd><dt>For</dt><dd>${esc(d.member)}</dd><dt>Date</dt><dd>${fmtDate(d.date)}</dd>
    ${d.doctor ? `<dt>Provider</dt><dd>${esc(d.doctor)}</dd>` : ''}${d.expiry ? `<dt>Valid until</dt><dd>${fmtDate(d.expiry)}</dd>` : ''}
    ${d.tags.length ? `<dt>Tags</dt><dd>${esc(d.tags.join(', '))}</dd>` : ''}${d.notes ? `<dt>Notes</dt><dd>${esc(d.notes)}</dd>` : ''}</dl>`;
  $('#viewDlg').showModal();
}
const downloadDoc = async d => saveBlob(await getBlob(d), d.fileName);
async function removeDoc(d) { if (await ask(`Delete "${d.title}"? This cannot be undone.`)) { await dbDel(d.id); docs = docs.filter(x => x.id !== d.id); toast('Document deleted'); render(); } }
async function toggleFav(d) { d.fav = !d.fav; await dbPut(d); render(); }
function openShare(d) {
  shareId = d.id; const s = d.share || {};
  $('#shOn').checked = !!s.on; $('#shDl').checked = !!s.dl; $('#shUntil').value = s.until || ''; $('#shDlg').showModal();
}
async function saveShare(send) {
  const d = docs.find(x => x.id === shareId);
  d.share = { on: $('#shOn').checked, dl: $('#shDl').checked, until: $('#shUntil').value };
  await dbPut(d); $('#shDlg').close(); render();
  if (!send) return toast('Sharing settings saved');
  if (shareState(d) !== 'on') return toast('Turn sharing on, and check the end date, to send a copy');
  if (!d.share.dl) return toast('This document is view only. Allow a downloadable copy to send it');
  const file = new File([await getBlob(d)], d.fileName, { type: d.type });
  if (navigator.canShare && navigator.canShare({ files: [file] })) { try { await navigator.share({ files: [file], title: d.title }); } catch { } }
  else { saveBlob(file, d.fileName); toast('Copy downloaded. Attach it to your email or chat'); }
}
async function stopShare(d) { d.share = { on: false, dl: false, until: '' }; await dbPut(d); toast('Sharing stopped'); render(); }

/* ================= Family, settings ================= */
function addPerson(e) {
  e.preventDefault(); const n = $('#pName').value.trim(), err = m => ($('#personErr').textContent = m);
  if (!n) return err('Enter a name.');
  if (members.some(m => m.toLowerCase() === n.toLowerCase())) return err('That person is already on your list.');
  members.push(n); ls.set('hs_members_' + user.id, members); $('#personDlg').close(); toast(n + ' added'); render();
}
async function removePerson(n) {
  if (members.length === 1) return toast('Keep at least one person on the list');
  if (docs.some(d => d.member === n)) return toast('Move or delete their documents first');
  if (!await ask(`Remove ${n} from your family list?`, 'Remove')) return;
  members = members.filter(m => m !== n); ls.set('hs_members_' + user.id, members); render();
}
async function changePassword(e) {
  e.preventDefault(); const err = m => ($('#pwErr').textContent = m), oldP = $('#pOld').value, newP = $('#pNew').value;
  if (!oldP || !newP) return err('Fill in all the password fields.');
  if (!pwOk(newP)) return err('New password needs 8 or more characters, with letters and numbers.');
  if (newP !== $('#pConf').value) return err('New passwords do not match.');
  try {
    const cur = await derive(oldP, user.salt, user.mode);
    if (cur.check !== user.hash) return err('Current password is incorrect.');
    err(''); const salt = b64(rnd(16)), nw = await derive(newP, salt, user.mode);
    for (const d of docs) { const plain = await decryptBuf(d, cur.key), r = await encrypt(plain, nw.key); d.enc = r.enc; d.iv = r.iv; await dbPut(d); }
    Object.assign(user, { salt, hash: nw.check }); ls.set('hs_users', users().map(u => u.id === user.id ? user : u));
    aesKey = nw.key; await saveProfile(); $('#pwForm').reset(); toast('Password updated');
  } catch (x) { err('Could not update the password: ' + x.message); }
}
function exportCsv() {
  const rows = [['Title', 'Category', 'Person', 'Date', 'Provider', 'Valid until', 'Tags', 'Notes', 'File'], ...docs.map(d => [d.title, d.category, d.member, d.date, d.doctor, d.expiry, d.tags.join('; '), d.notes, d.fileName])];
  saveBlob(new Blob([rows.map(r => r.map(c => '"' + String(c ?? '').replace(/"/g, '""') + '"').join(',')).join('\n')], { type: 'text/csv' }), 'healthshelf-documents.csv');
}
async function deleteAccount() {
  if (!await ask('Delete your account and every document? This cannot be undone.', 'Delete everything')) return;
  for (const d of docs) await dbDel(d.id);
  ls.set('hs_users', users().filter(u => u.id !== user.id)); ls.del('hs_members_' + user.id); logout('Your account was deleted.');
}

/* ================= Profile (details, photo, medical ID) ================= */
const BLOOD = ['A+', 'A-', 'B+', 'B-', 'AB+', 'AB-', 'O+', 'O-', 'Unknown'], GENDERS = ['Female', 'Male', 'Other', 'Prefer not to say'];
const ageOf = dob => { const b = new Date(dob + 'T00:00'), n = new Date(); let a = n.getFullYear() - b.getFullYear(); if (n < new Date(n.getFullYear(), b.getMonth(), b.getDate())) a--; return a; };
const initial = () => esc(user.name.trim()[0].toUpperCase());
const avatarInner = () => profile && profile.photo ? `<img src="${profile.photo}" alt="">` : initial();
const setPic = (p, src) => { $('#' + p + 'Pic').innerHTML = src ? `<img src="${src}" alt="">` : initial(); };
function updateUser() {
  const p = profile || {};
  $('#who').textContent = $('#setName').textContent = user.name; $('#avatar').innerHTML = avatarInner();
  $('#whoMail').textContent = p.dob ? `${ageOf(p.dob)} years${p.blood && p.blood !== 'Unknown' ? ' · ' + p.blood : ''}` : user.email;
}
function pfFields(p, d = {}, withName = false) {
  const opt = (arr, cur) => '<option value="">Select</option>' + arr.map(x => `<option${x === cur ? ' selected' : ''}>${x}</option>`).join('');
  const inp = (id, label, val, extra = '') => `<label class="field">${label}<input id="${p}${id}" value="${esc(val)}" ${extra}></label>`;
  const area = (id, label, val, ph) => `<label class="field">${label}<textarea id="${p}${id}" rows="2" maxlength="300" placeholder="${ph}">${esc(val)}</textarea></label>`;
  return `<div class="photo"><span class="avatar xl" id="${p}Pic">${d.photo ? `<img src="${d.photo}" alt="">` : initial()}</span>
    <div><label class="btn ghost sm">Upload photo<input type="file" accept="image/*" hidden data-photo="${p}"></label> <button type="button" class="btn ghost sm" data-rmphoto="${p}">Remove</button>
    <small>Optional. The photo is resized and kept on this device.</small></div></div>
  <div class="two">
    ${withName ? inp('Name', 'Full name', user.name, 'maxlength="60"') + `<label class="field">Email<input value="${esc(user.email)}" disabled></label>` : ''}
    ${inp('Dob', 'Date of birth (required)', d.dob || '', `type="date" max="${new Date().toISOString().slice(0, 10)}"`)}
    <label class="field">Gender (required)<select id="${p}Gender">${opt(GENDERS, d.gender)}</select></label>
    <label class="field">Blood group (required)<select id="${p}Blood">${opt(BLOOD, d.blood)}</select></label>
    ${inp('Phone', 'Phone number', d.phone || '', 'type="tel" maxlength="16"')}
    ${inp('Height', 'Height (cm)', d.height || '', 'type="number" min="30" max="260"')}
    ${inp('Weight', 'Weight (kg)', d.weight || '', 'type="number" min="2" max="400" step="0.1"')}
    ${inp('EmName', 'Emergency contact name', d.emName || '', 'maxlength="60"')}
    ${inp('EmPhone', 'Emergency contact phone', d.emPhone || '', 'type="tel" maxlength="16"')}
  </div>
  ${area('Allergies', 'Allergies', d.allergies || '', 'For example penicillin, peanuts, or None')}
  ${area('Conditions', 'Medical conditions', d.conditions || '', 'For example asthma, diabetes, or None')}
  ${area('Meds', 'Regular medicines', d.meds || '', 'Name and dose, or None')}`;
}
const readProfile = p => { const v = id => $('#' + p + id).value.trim(); return { dob: v('Dob'), gender: v('Gender'), blood: v('Blood'), phone: v('Phone'), height: v('Height'), weight: v('Weight'), emName: v('EmName'), emPhone: v('EmPhone'), allergies: v('Allergies'), conditions: v('Conditions'), meds: v('Meds') }; };
function checkProfile(x) {
  const phone = /^[+\d][\d\s-]{6,15}$/;
  if (!x.dob) return 'Enter your date of birth.';
  const a = ageOf(x.dob); if (isNaN(a) || a < 0 || a > 120) return 'Enter a valid date of birth.';
  if (!x.gender) return 'Choose your gender.';
  if (!x.blood) return 'Choose your blood group, or pick Unknown if you are not sure.';
  if (x.phone && !phone.test(x.phone)) return 'Enter a valid phone number, digits only.';
  if (x.emPhone && !phone.test(x.emPhone)) return 'Enter a valid emergency contact phone number.';
  if (x.height && (+x.height < 30 || +x.height > 260)) return 'Height should be between 30 and 260 cm.';
  if (x.weight && (+x.weight < 2 || +x.weight > 400)) return 'Weight should be between 2 and 400 kg.';
  return '';
}
async function loadProfile(u) {
  try {
    if (!u.pdata) return null;
    if (u.pdata.plain) return JSON.parse(u.pdata.plain);
    return JSON.parse(new TextDecoder().decode(await crypto.subtle.decrypt({ name: 'AES-GCM', iv: unb64(u.pdata.iv) }, aesKey, unb64(u.pdata.enc))));
  } catch { return null; }
}
async function saveProfile() {
  if (!profile) return;
  const json = JSON.stringify(profile);
  if (aesKey) { const r = await encrypt(te.encode(json)); user.pdata = { iv: b64(r.iv), enc: b64(r.enc) }; } else user.pdata = { plain: json };
  ls.set('hs_users', users().map(u => u.id === user.id ? user : u));
}
function readPhoto(file) {
  return new Promise((res, rej) => {
    if (!file || !file.type.startsWith('image/')) return rej(new Error('Choose an image file.'));
    const img = new Image(), u = URL.createObjectURL(file);
    img.onload = () => {
      const c = document.createElement('canvas'), m = Math.min(img.width, img.height); c.width = c.height = 256;
      c.getContext('2d').drawImage(img, (img.width - m) / 2, (img.height - m) / 2, m, m, 0, 0, 256, 256);
      URL.revokeObjectURL(u); res(c.toDataURL('image/jpeg', .82));
    };
    img.onerror = () => rej(new Error('Could not read that image.')); img.src = u;
  });
}
async function onPhoto(input) {
  const p = input.dataset.photo, err = $(p === 'ob' ? '#obErr' : '#pfErr');
  try { tmpPhoto = await readPhoto(input.files[0]); setPic(p, tmpPhoto); err.textContent = ''; } catch (x) { err.textContent = x.message; }
  input.value = '';
}
async function submitProfile(e, p) {
  e.preventDefault(); const err = $(p === 'ob' ? '#obErr' : '#pfErr'), x = readProfile(p), m = checkProfile(x);
  if (m) { err.textContent = m; return; }
  if (p === 'pf') { const n = $('#pfName').value.trim(); if (!n) { err.textContent = 'Name cannot be empty.'; return; } user.name = n; }
  profile = { ...(profile || {}), ...x, done: true };
  if (tmpPhoto !== undefined) profile.photo = tmpPhoto;
  try { await saveProfile(); } catch { err.textContent = 'Could not save your details.'; return; }
  err.textContent = ''; tmpPhoto = undefined;
  if (p === 'ob') openApp(); else { updateUser(); toast('Profile saved'); render(); }
}
function showOnboarding() {
  tmpPhoto = undefined; $('#auth').hidden = true; $('#app').hidden = true; $('#onboard').hidden = false;
  $('#obHello').textContent = `Welcome, ${user.name.split(' ')[0]}`; $('#obFields').innerHTML = pfFields('ob', profile || {}, false);
  $('#obErr').textContent = ''; window.scrollTo(0, 0);
}
function rProfile() {
  tmpPhoto = undefined; const p = profile || {};
  $('#v-profile').innerHTML = `<div class="panel-card prof-head"><span class="avatar xl">${avatarInner()}</span><div><h2>${esc(user.name)}</h2>
    <p class="note">${esc(user.email)}${p.dob ? ' · ' + ageOf(p.dob) + ' years' : ''}${p.blood ? ' · Blood group ' + esc(p.blood) : ''}</p></div></div>
    <form class="panel-card" id="pfForm" novalidate><h2>Personal and health details</h2>${pfFields('pf', p, true)}<p class="err" id="pfErr" role="alert"></p>
    <div><button class="btn" type="submit">Save profile</button></div></form>`;
}
function medId() {
  const p = profile || {}, kv = (k, v) => `<dt>${k}</dt><dd>${v ? esc(v) : '<span class="hint-inline">Not added</span>'}</dd>`;
  return `<div class="panel-card"><h2>My medical ID</h2><dl class="detail">${kv('Age', p.dob ? ageOf(p.dob) + ' years' : '')}${kv('Blood group', p.blood)}${kv('Height / weight', [p.height && p.height + ' cm', p.weight && p.weight + ' kg'].filter(Boolean).join(' · '))}
    ${kv('Allergies', p.allergies)}${kv('Conditions', p.conditions)}${kv('Medicines', p.meds)}${kv('Emergency contact', p.emName ? p.emName + (p.emPhone ? ' · ' + p.emPhone : '') : '')}</dl>
    <div class="quick" style="margin-top:12px"><button class="btn ghost sm" data-view="profile">Edit profile</button></div></div>`;
}

/* ================= Events ================= */
function bind() {
  $('#tabLogin').onclick = () => showTab('login'); $('#tabSignup').onclick = () => showTab('signup');
  $('#loginForm').addEventListener('submit', login); $('#signupForm').addEventListener('submit', signup);
  $('#sPass').addEventListener('input', meter);
  $('#logoutBtn').onclick = () => logout(); $('#obLogout').onclick = () => logout();
  $('#obForm').addEventListener('submit', e => submitProfile(e, 'ob'));
  document.addEventListener('submit', e => { if (e.target.id === 'pfForm') submitProfile(e, 'pf'); });
  document.addEventListener('change', e => { if (e.target.dataset && e.target.dataset.photo) onPhoto(e.target); });
  $('#themeBtn').onclick = () => { const t = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark'; document.documentElement.dataset.theme = t; ls.set('hs_theme', t); };
  $('#addBtn').onclick = () => openForm();
  $('#search').oninput = e => { S.q = e.target.value; rDocs(); };
  $('#fCatSel').onchange = e => { S.cat = e.target.value; rDocs(); };
  $('#fPerson').onchange = e => { S.member = e.target.value; rDocs(); };
  $('#fProv').onchange = e => { S.prov = e.target.value; rDocs(); };
  $('#sortSel').onchange = e => { S.sort = e.target.value; rDocs(); };
  $('#favOnly').onchange = e => { S.fav = e.target.checked; rDocs(); };
  $('#cancelBtn').onclick = () => $('#formDlg').close(); $('#closeView').onclick = () => $('#viewDlg').close();
  $('#docForm').addEventListener('submit', saveDoc); $('#file').onchange = e => pick(e.target.files[0]);
  const drop = $('#drop');
  ['dragenter', 'dragover'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.add('over'); }));
  ['dragleave', 'drop'].forEach(ev => drop.addEventListener(ev, e => { e.preventDefault(); drop.classList.remove('over'); }));
  drop.addEventListener('drop', e => pick(e.dataTransfer.files[0]));
  $('#viewDlg').addEventListener('close', () => { if (objUrl) { URL.revokeObjectURL(objUrl); objUrl = null; } });
  $('#shCancel').onclick = () => $('#shDlg').close(); $('#shSave').onclick = () => saveShare(false); $('#shSend').onclick = () => saveShare(true);
  $('#personForm').addEventListener('submit', addPerson); $('#personCancel').onclick = () => $('#personDlg').close();
  $('#pwForm').addEventListener('submit', changePassword);
  $('#lockSel').onchange = e => { ls.set('hs_lock_min', +e.target.value); resetIdle(); toast('Auto-logout updated'); };
  $('#csvBtn').onclick = exportCsv; $('#delAcct').onclick = deleteAccount;
  $('#notifBtn').onclick = async () => { try { toast((await Notification.requestPermission()) === 'granted' ? 'Browser reminders are on' : 'Browser reminders were not allowed'); } catch { toast('This browser does not support notifications'); } };
  ['click', 'keydown', 'mousemove', 'touchstart'].forEach(ev => document.addEventListener(ev, resetIdle, { passive: true }));

  document.addEventListener('click', e => {
    const t = e.target, eye = t.closest('[data-eye]'), tabBtn = t.closest('[data-tab]');
    if (eye) { const i = $('#' + eye.dataset.eye); i.type = i.type === 'password' ? 'text' : 'password'; eye.textContent = i.type === 'password' ? 'Show' : 'Hide'; return; }
    if (tabBtn) return showTab(tabBtn.dataset.tab);
    if (!user) return;
    const rp = t.closest('[data-rmphoto]'); if (rp) { tmpPhoto = ''; return setPic(rp.dataset.rmphoto, ''); }
    const v = t.closest('[data-view]'); if (v) return go(v.dataset.view);
    const c = t.closest('[data-cat]'); if (c) { S.cat = c.dataset.cat; S.member = 'all'; S.prov = 'all'; S.q = ''; $('#search').value = ''; return go('documents'); }
    const q = t.closest('[data-quick]'); if (q) return q.dataset.quick === 'add' ? openForm() : ($('#pName').value = '', $('#personErr').textContent = '', $('#personDlg').showModal());
    const f = t.closest('[data-fam]'); if (f) { S.member = f.dataset.fam; S.cat = 'all'; S.prov = 'all'; return go('documents'); }
    const rm = t.closest('[data-rm]'); if (rm) return removePerson(rm.dataset.rm);
    const b = t.closest('[data-act]'); if (!b) return;
    const d = docs.find(x => x.id === (b.closest('[data-id]') || {}).dataset?.id); if (!d) return;
    ({ view: viewDoc, download: downloadDoc, share: openShare, edit: openForm, delete: removeDoc, fav: toggleFav, unshare: stopShare })[b.dataset.act](d);
  });
}

/* ================= Start ================= */
(async function init() {
  document.documentElement.dataset.theme = ls.get('hs_theme', matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light');
  idb = await openDB(); bind(); $('#auth').hidden = false; window.__hsReady = true;
})();
