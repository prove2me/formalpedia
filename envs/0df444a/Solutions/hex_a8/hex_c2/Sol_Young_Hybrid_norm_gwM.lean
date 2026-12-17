-- Prove2me | solution 1 for Young.Hybrid.norm_gwM
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:33.703156+00:00
-- url     : https://prove2.me/submissions/c1d23406-0ccd-4d90-bbca-0e849f9f4655

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Theorems.hex_12.hex_ed.Thm_Young_Hybrid_gwC_pos
import Mathlib

/-!
# The Gaussian-log weight and its Mellin inversion (Theorem 1.5, stage A3)

`w(x) = c·exp(-(log x)²)` with `c = exp((log 2)²)`, so `w ≥ 1` on `[1/2, 1]` (`one_le_lgw`).
Its Mellin transform is `w̃(s) = c√π·exp(s²/4)`, with `|w̃(σ + it)| = c√π·exp((σ² - t²)/4)`
(`norm_gwM`), and Mellin inversion holds on every vertical line (`lgw_inversion`):
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt` for `y > 0`. The proof is a Gaussian integral
(`integral_kernel_exp`) after `y = e^v`. Summing over `n` with `Σ |a_n| n^{-σ} < ∞` gives
`Σ a_n w(n/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_n n^{-(σ + it)} dt` (`lgw_sum_inversion`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

























end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

theorem solution (σ t : ℝ) :
    ‖gwM (σ + t * I)‖ = gwC * Real.sqrt Real.pi * Real.exp ((σ ^ 2 - t ^ 2) / 4) := by
  unfold gwM
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg gwC_pos.le, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  congr 2
  simp [sq]
