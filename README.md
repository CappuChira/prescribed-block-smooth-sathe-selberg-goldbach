# Prescribed-Block Short-Interval Smooth Sathe–Selberg and Liouville-Parity Goldbach

Self-contained ArXiv manuscript, 100% pure-standard-library Python verification suite, and standalone zero-axiom Lean 4.36.0 kernel certificate establishing unconditional **prescribed-block short-interval asymptotics** for smooth binary Goldbach representations
$$N = p + s \qquad \bigl(p \le H = X^\eta,\; s \in \mathcal{S}(X, y),\; \Omega(s) = k \text{ or } \lambda(s) = (-1)^{\Omega(s)} = \pm 1\bigr)$$
over connected macroscopic blocks $N \in [X, X + X^\theta]$, together with **pointwise short-interval ternary asymptotics** $N = p_1 + p_2 + s$ ($p_1, p_2 \le N^\eta$) valid for *every* sufficiently large integer $N$ (zero exceptional set), uniformly across the Vinogradov–Korobov smoothness range $\exp(C_0(\log X)^{2/3}(\log\log X)^{4/3}) \le y \le 2X$.

**Zero unrefereed dependencies**: every analytic input in `paper/refs.bib` is strictly peer-reviewed (100% live Crossref `200 OK` journal/book DOIs, zero preprints in `paper/refs.bib`).

## Main Theorems

1. **Combinatorial Floor $\Omega(s) \ge \lceil v \rceil$, Mirror Upper Odd Ceiling, & Upward Smooth Erdős–Kac Shift (Theorem 1.1 & Section 2)**:
   - Every $y$-smooth integer $s \in \mathcal{S}(X, y)$ satisfies the exact combinatorial floor $\Omega(s) \ge \lceil \log s / \log y \rceil$ (verified with `0 / 13,726` violations on $s \in (10^4, 10^5]$ at $y = 100, v = 2.5$), eliminating sub-threshold layers $k < \lceil v \rceil$ cleanly without classical parity-barrier entanglement.
   - Mirror upper odd-parity ceiling: every odd $s \le X$ obeys $\Omega(s) \le \lfloor \log X / \log 3 \rfloor$, forcing every smooth integer in high tails $k > \lfloor \log X / \log 3 \rfloor$ to be even (`100.0%` even at $k = 12, X = 10^5$).
   - Conditional smooth Erdős–Kac mean $\mu_{\mathrm{HT}}(X, y) = \sum_{p \le y}(p^{\alpha_1} - 1)^{-1} \sim \log\log y + v$ shifts sharply upward above the classical Erdős–Kac mean $\log\log X$ (`5.8180` empirical / `6.5831` saddle vs. `2.4435` classical at $X = 10^5, y = 50$, a `2.38x` upward shift).

2. **Coupled 2D Hildebrand–Tenenbaum Saddle $(\alpha_k, r_k)$ & Layer-Dependent VK Margin (Theorem 1.2 & Section 3)**:
   - Extracting $\Omega(s) = k$ from $\zeta(s, y; z) = \prod_{p \le y}(1 - z p^{-s})^{-1}$ couples the saddle into
     $$\sum_{p \le y} \frac{r_k \log p}{p^{\alpha_k} - r_k} = \log X, \qquad \sum_{p \le y} \frac{r_k}{p^{\alpha_k} - r_k} = k \qquad (0 < r_k < 2^{\alpha_k}).$$
   - Strict Cauchy–Schwarz positivity of the $2 \times 2$ covariance determinant $\Delta = C_{20} C_{00} - C_{10}^2 > 0$ proves strict joint monotonicity $\frac{\partial \alpha_k}{\partial k} = C_{10}/\Delta > 0$ and $\frac{\partial r_k}{\partial k} = r_k C_{20}/\Delta > 0$: at $X = 10^5, y = 200$, layers $k \in \{3, 5, 7, 10\}$ yield $r_k = [0.1169, 0.9225, 1.4062, 1.8353]$ and $\alpha_k = [0.1632, 0.7108, 0.8831, 1.0747]$, crossing $r = 1$ at $k = \mu_{\mathrm{HT}} = 5.2459$ and approaching the $p = 2$ pole $2^{\alpha_k}$ in high tails ($r_k / 2^{\alpha_k} \uparrow 0.8714 \to 1^-$).
   - Central layers $|k - \mu_{\mathrm{HT}}| = O(\sigma_{\mathrm{HT}})$ incur only the non-polynomial density factor $(2\pi\sigma_{\mathrm{HT}}^2)^{-1/2}$ and preserve the full **`75.70x`** Vinogradov–Korobov Parseval margin at $\log X = 10^{12}$ (**`652.08x`** at $\log X = 10^{18}$), whereas extreme tails pay large-deviation degradation $\frac{\log Q_0}{2 v \log v + 2 I_k}$ (falling from `75.70x` at $Z = 0$ to `12.40x` at $Z = 50$, `3.53x` at $Z = 100$, and $< 1\times$ past $Z_{\mathrm{crit}} = 191.29$).

3. **Sign-Alternating Buchstab–Liouville Parity Wave in $v = \frac{\log X}{\log y}$ vs. VK Equidistribution (Theorem 1.3 & Section 4)**:
   - Proves the exact signed Buchstab–Liouville identity $L(X, y) = L(X) + \sum_{y < p \le X} L(X/p, p)$, whose minus sign from $\lambda(p) = -1$ drives a damped sign-alternating parity wave across integer smoothness thresholds $v = 1, 2, 3, \dots$ (`+3.00%` at $y = 10{,}000, v = 1.25$ $\to$ `-2.19%` at $y = 200, v = 2.17$ $\to$ `+0.78%` at $y = 50, v = 2.94$ for $X = 10^5$).
   - Contrasts finite-$v$ parity oscillation against asymptotic $50\%/50\%$ equidistribution across the Vinogradov–Korobov range via Halász–Tenenbaum–Wu, Drappeau, and Matomäki–Radziwiłł–Tao cancellation, establishing unconditional prescribed-block binary ($\theta \ge \frac{3}{4}, \eta > 1 - \theta + \frac{2}{v}$) and pointwise ternary ($\eta > \frac{1}{2} + \frac{1}{v}$) Liouville-parity Goldbach asymptotics for both $\lambda(s) = +1$ and $\lambda(s) = -1$.

4. **Completely Multiplicative Bilinear Splitting & $z$-Deformed Siegel Closure (Theorem 1.4, Proposition 5.1 & Section 5)**:
   - Exploits exact complete multiplicativity of $z^{\Omega(s)}\mathbf{1}_{P^+(s)\le y}$ and $\lambda(s)\mathbf{1}_{P^+(s)\le y}$ (contrasted against non-completely-multiplicative $\omega(s)$ and $\mu^2(s)$) for lossless smooth bilinear minor-arc splitting across $|z| = r_k$.
   - Establishes the exact $z$-deformed local Ramanujan multiplier $\mu_r(p; \alpha) = \frac{r p^{1-\alpha} - 1}{p - 1}$, exact unit-mean positive singular-series factors $s_p(N; \alpha, r)$ throughout $0 < r < 2^\alpha$, and local Siegel bound $B_r(p; \alpha) = \frac{p|r p^{1-\alpha} - 1|}{(p-1)^2} < \frac{1}{2}$. On the Vinogradov–Korobov limit $\alpha \to 1^-$, this yields **$p_{\mathrm{clear}}(r) = 3$** on the entire central band $r \in (\frac{1}{3}, \frac{5}{3})$, shifting upward to **universal clearance $p_{\mathrm{clear}}(r) = 5$** across both extreme tails $r \in (0, \frac{1}{3}] \cup [\frac{5}{3}, 2)$ ($\sup_{r \in (0, 2)} B_r(5; 1) = \frac{5}{16} < \frac{1}{2}$), verified across `90` brute-force binary and ternary character-sum cases (including $p \mid N$) with `max_ratio = 1.000000`.

## Strict Scope Separation: Machine Checks vs. Analytic Proofs

| Layer | Exact Scope Checked / Proved | Explicitly Outside Scope |
| :--- | :--- | :--- |
| **`lean/PrescribedBlockSmoothSatheSelbergGoldbach.lean`** | Standalone Lean 4.36.0 (`0` imports, `0` Mathlib, `0` `sorry`, `0` `omega`/`rw`/`simp`, literally `[]` zero axioms on all 8 theorems): certifies hard combinatorial floors $\Omega(s) \ge 3$ (`57` $7$-smooth integers in `(49, 343]`, `0` violations) and $\Omega(s) \ge 4$ (`35` $5$-smooth integers in `(125, 625]`, `0` violations) plus mirror upper odd ceiling (`0` odd exceptions for $\Omega(s) \ge 5$ on `[1, 242]`); exact upward smooth mean shift across $y \in \{5, 11, 29, 200\}$ on $X = 200$; strict $2 \times 2$ covariance determinant positivity $\Delta > 0$ and solved 2D saddle monotonicity at $k \in \{3, 5, 7, 10\}$; VK Parseval margins (`> 75x` at $10^{12}$, `> 652x` at $10^{18}$) vs. large-deviation tail breakdown at $Z = 200$; exact signed Buchstab–Liouville identities on $X = 80$ and finite sign flips on $X = 200$; exact complete multiplicativity across all `576` pairs `(a, b)` in `[1, 24]^2` vs. $\omega$/$\mu^2$ counterexamples plus Phase I thresholds; exact $z$-deformed unit-mean singular factors and VK Siegel cutoff shift $p_{\mathrm{clear}}(r) \in \{3, 5\}$; and finite Sathe–Selberg ($k = 3$) and dual-sign Liouville-parity ($\lambda = \pm 1$) binary/ternary Goldbach positivity. | Does **not** formalize infinite asymptotics ($X, N \to \infty$), Cauchy bivariate contour integrals, Alladi / Hildebrand–Tenenbaum asymptotic expansions, Halász–Tenenbaum–Wu cancellation, Matomäki–Radziwiłł–Tao Fourier uniformity, Guth–Maynard large-value bounds, or circle-method integrals. |
| **`python/verify_prescribed_block_smooth_sathe_selberg_goldbach.py`** | 100% pure-stdlib (`python -I`, zero third-party packages): verifies the `0 / 13,726` combinatorial floor ($X = 10^5, y = 100$), mirror odd ceiling ($3^{11} > 10^5$), upward smooth Erdős–Kac shift (`5.8180` vs `2.4435` at $y = 50$), coupled 2D saddle $(\alpha_k, r_k)$ and Jacobian positivity at $X = 10^5, y = 200$, VK central margin (`75.70x` at $10^{12}$, `652.08x` at $10^{18}$) vs. tail degradation, exact Buchstab–Liouville identity and `+3.00% -> -2.19% -> +0.78%` parity wave, complete multiplicativity and $z$-deformed Siegel closure across `90` brute-force binary/ternary character-sum cases (`max_ratio = 1.000000`), `16` 50-digit `Decimal` manuscript audits, static LaTeX/BibTeX/live-Crossref/zero-PII audits across all 9 files, and live Lean 4.36.0 execution. | Bounded finite computations do **not** prove universal analytic statements for arbitrary $X, N \to \infty$. |
| **`paper/main.tex`** | Contains all complete, unconditional human-readable analytic proofs of Theorems 1.1–1.4 and Proposition 5.1 built exclusively on the 64 strictly peer-reviewed references in `paper/refs.bib`. | External analytic theorems are cited from peer-reviewed journals/books; unrefereed preprints are excluded from `paper/refs.bib`. |

## Repository Layout

- `README.md` — Package overview, main theorems, strict scope separation, and reproduction commands
- `CITATION.cff` — Standard CFF 1.2.0 citation metadata
- `LICENSE` — MIT License
- `.gitignore` — Clean build/cache ignore rules
- `paper/main.tex` — Complete self-contained ArXiv LaTeX manuscript
- `paper/refs.bib` — 64 strictly peer-reviewed BibTeX entries (100% live Crossref `200 OK` DOIs, zero preprints)
- `lean/PrescribedBlockSmoothSatheSelbergGoldbach.lean` — Standalone zero-Mathlib Lean 4.36.0 kernel certificate (8/8 theorems, `< 15s`, literally `[]` zero axioms)
- `python/verify_prescribed_block_smooth_sathe_selberg_goldbach.py` — 100% pure-stdlib Python verifier
- `python/README.md` — Verification suite guide

## Quick Reproduction

```bash
lean lean/PrescribedBlockSmoothSatheSelbergGoldbach.lean
python -I python/verify_prescribed_block_smooth_sathe_selberg_goldbach.py
```
