// Keeps the site opening where the signal is weak: the newest page when there is a connection, the last saved one when not.
// When the site is closed (the server answers 404) the saved copy is erased, and a copy older than HOURS is never shown.
const HOURS = 12, KEEP = 'bmwdc-r2', HOME = '/bm-wdc/';
const LIBS = ['https://fonts.googleapis.com/css2?family=IBM+Plex+Mono:wght@500;700&family=IBM+Plex+Sans:wght@400;600;700&display=swap', 'https://cdn.jsdelivr.net/npm/jsqr@1.4.0/dist/jsQR.js'];
const OK_HOSTS = ['fonts.googleapis.com', 'fonts.gstatic.com', 'cdn.jsdelivr.net'];

self.addEventListener('install', e => e.waitUntil((async () => {
  const c = await caches.open(KEEP);
  await c.add(new Request(HOME, { cache: 'reload' })); await c.put(HOME + 'saved-at', new Response(String(Date.now())));
  await Promise.allSettled(LIBS.map(u => c.add(u)));
  await self.skipWaiting();
})()));

self.addEventListener('activate', e => e.waitUntil((async () => {
  for (const k of await caches.keys()) if (k.startsWith('bmwdc-') && k !== KEEP) await caches.delete(k);
  await self.clients.claim();
})()));

// every address on this site is the same app: it reads the tag from the address
async function page() {
  const c = await caches.open(KEEP), at = await c.match(HOME + 'saved-at'), young = at && Date.now() - +(await at.text()) < HOURS * 36e5, saved = young ? await c.match(HOME) : null;
  const fresh = fetch(HOME, { cache: 'no-cache' }).then(async r => { if (r.ok) { c.put(HOME, r.clone()); c.put(HOME + 'saved-at', new Response(String(Date.now()))); } else if ([401, 403, 404, 410].includes(r.status)) { await caches.delete(KEEP); self.registration.unregister(); } return r; });
  if (!saved) return fresh;
  const wait = new Promise(r => setTimeout(r, 2500));
  const got = await Promise.race([fresh.catch(() => null), wait]);
  return got && (got.ok || [401, 403, 404, 410].includes(got.status)) ? got : saved.clone();
}
async function library(req) {
  const c = await caches.open(KEEP), saved = await c.match(req);
  if (saved) return saved;
  const r = await fetch(req); if (r.ok) c.put(req, r.clone()); return r;
}
self.addEventListener('fetch', e => {
  const u = new URL(e.request.url); if (e.request.method !== 'GET') return;
  if (e.request.mode === 'navigate' && u.pathname.startsWith(HOME)) e.respondWith(page());
  else if (OK_HOSTS.includes(u.hostname)) e.respondWith(library(e.request));
});
