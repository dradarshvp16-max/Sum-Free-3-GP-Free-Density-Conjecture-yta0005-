# Lean 4 Formalization: Disproof of YTA-0005

A self-contained **Lean 4 / Mathlib4** (`v4.37.1`) formalization refuting **YTA-0005** (*Sum-Free & 3-GP-Free Density Conjecture*, posed Nov 29, 2026 on YetToAsk).

## Problem Statement

Let $f(n)$ be the maximum size of $A \subseteq \{1, \dots, n\}$ containing neither a **Schur triple** ($x + y = z$) nor a non-trivial **3-term geometric progression** ($x < y < z$ with $xz = y^2$). YTA-0005 asked whether $\lim_{n \to \infty} f(n)/n = \frac{1}{2} c_{\mathrm{GP}}$.

## Proof Overview

1. **Lower bound (`YTA0005.f_div_ge_429_1000`):** Using $D_8 = \{1, 2, 3, 5, 8, 12, 17, 25\}$ (satisfying $b^2 \ge 2a^2$ for $a < b$), $A_n(D_8) = \{ s d^2 \in (\lfloor n/2 \rfloor, n] : s \text{ squarefree},\; d \in D_8 \}$ is sum-free and 3-GP-free, and satisfies $f(n)/n \ge 429/1000 = 0.429$ for all $n \ge 10^{12}$.
2. **Upper bound (`YTA0005.card_avoidsRatio2GP_le`):** Disjoint triples $\{m, 2m, 4m\}$ with $v_2(m) \equiv 0 \pmod 3$ prove every 3-GP-free set has upper density $\le 6/7$, so $\frac{1}{2} c_{\mathrm{GP}} \le \frac{3}{7} \approx 0.428571 < 0.429$.

## Build & Verify

```bash
lake exe cache get
lake build
lake env lean Verify.lean
```

All main theorems (`yta0005_refutation_uniform`, `yta0005_false`) depend only on `[propext, Classical.choice, Quot.sound]`.
