-- Prove2me | solution 1 for Young.Hybrid.one_le_lgw
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:36.531368+00:00
-- url     : https://prove2.me/submissions/b8594b95-3b21-46f1-a5e7-89fe426446da

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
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

theorem solution {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 1) : 1 ≤ lgw x := by
  unfold lgw gwC
  rw [← Real.exp_add]
  have hx : 0 < x := by linarith
  have hl1 : Real.log x ≤ 0 := Real.log_nonpos hx.le h2
  have hl2 : -Real.log 2 ≤ Real.log x := by
    rw [← Real.log_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    exact Real.log_le_log (by norm_num) h1
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact Real.one_le_exp_iff.mpr (by nlinarith)
