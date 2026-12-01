# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Sathe–Selberg and Liouville-Parity Goldbach*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages, zero `PIL`/`numpy`/`scipy`; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothSatheSelbergGoldbach.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, high-precision `Decimal`, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_sathe_selberg_goldbach.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothSatheSelbergGoldbach.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, 50-digit `Decimal` inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Combinatorial Floor $\Omega(s) \ge \lceil v \rceil$, Upper Odd Ceiling & Upward Smooth Erdős–Kac Shift (R1)**: Verifies `0 / 13,726` violations of $\Omega(s) \ge 3$ on $s \in (10^4, 10^5]$ at $y = 100$, confirms `0` odd integers with $\Omega(s) \ge 11$ up to $10^5$ ($3^{11} = 177{,}147 > 10^5$), and verifies the monotonic upward shift of empirical and saddle-predicted smooth means across $y \in \{10000, 1000, 200, 50, 20\}$ (`5.8180` empirical vs. `2.4435` classical $\log\log X$ at $y = 50$).
2. **Coupled 2D Hildebrand–Tenenbaum Saddle $(\alpha_k, r_k)$ & Layer-Dependent VK Margin (R2)**: Solves the coupled 2D saddle system at $X = 10^5, y = 200$ for $k \in \{3, 5, 7, 10\}$, certifies strict Cauchy–Schwarz positivity of the $2 \times 2$ covariance determinant $\Delta = C_{20}C_{00} - C_{10}^2 > 0$, joint monotonicity of $(\alpha_k, r_k)$ crossing $r = 1$ at $k = \mu_{\mathrm{HT}} = 5.2459$, rising $p = 2$ pole proximity $r_k / 2^{\alpha_k} \uparrow 0.8714$, central VK Parseval margins (`75.70x` at $\log X = 10^{12}$, `652.08x` at $10^{18}$), and explicit large-deviation tail degradation across $Z \in \{0, 10, 50, 100, 150, 200\}$.
3. **Sign-Alternating Buchstab–Liouville Parity Wave (R3)**: Verifies the exact signed Buchstab–Liouville identity $L(X, y) = L(X) + \sum_{y < p \le X} L(\lfloor X/p \rfloor, p)$ across multiple $(X, y)$ pairs and confirms the sign-alternating parity wave across $v = \log X / \log y$ (`+3.00%` at $y = 10{,}000, v = 1.25$ $\to$ `-2.19%` at $y = 200, v = 2.17$ $\to$ `+0.78%` at $y = 50, v = 2.94$).
4. **Completely Multiplicative Splitting & $z$-Deformed Siegel Closure (R4)**: Verifies complete multiplicativity of $\Omega(ab)$ and $\lambda(ab)$ across all $100 \times 100$ pairs (contrasted against $\omega$ and $\mu^2$), exact unit-mean positive local singular factors $s_p(N; \alpha, r)$, exact VK cutoff transition $p_{\mathrm{clear}}(r) = 3$ on $r \in (\frac{1}{3}, \frac{5}{3})$ vs. universal $p_{\mathrm{clear}}(r) = 5$ on extreme tails, and `90` brute-force binary + ternary character-sum cases across central and tail radii ($r \in \{0.2, 1.0, 1.4, 1.8\}$, including $p \mid N$) with `max_ratio = 1.000000`.
5. **High-Precision 50-Digit `Decimal` Manuscript Audit**: Independently audits 16 numerical constants, decimal expansions, and inequalities in `paper/main.tex` using 50-digit `decimal.Decimal` arithmetic.
6. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies `0` undefined refs/cites, `0` unused bib keys, balanced environments, synced citation count (`64`), `100%` live Crossref `200 OK` peer-reviewed DOIs (`0` preprints in `paper/refs.bib`), and `0` raw PII hits across all 9 package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothSatheSelbergGoldbach.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
