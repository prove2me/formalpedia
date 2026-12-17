-- Prove2me | solution 1 for Young.Hybrid.peetre
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:35:47.817983+00:00
-- url     : https://prove2.me/submissions/5561f33c-d450-42d4-93ec-e8143aa59551

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# The gamma factor `γ_s(r)` of Young's (4.4) (Theorem 1.5, stage A1)

* `norm_deriv_digamma_sub_inv_le`: `|ψ'(z) - 1/z| ≤ C_δ/|z|²` for `Re z ≥ δ`, by the Cauchy
  estimate applied to `ψ(z) - log z + 1/(2z)`.
-/

open Filter Topology MeasureTheory Set Metric

namespace Young.Hybrid














/-! ### The gamma factor and its size -/















end Young.Hybrid



open Filter Topology MeasureTheory Set Metric
open Young
open Young.Hybrid

/-- `(1 + |y ± r|/2)^{-e} ≤ (1 + |y|)^e (1 + |r|)^{-e} 2^e` for `e ≥ 0` (Peetre). -/
theorem solution {y r e : ℝ} (he : 0 ≤ e) (t : ℝ) (ht : |t| = |y + r| ∨ |t| = |y - r|) :
    (1 + |t / 2|) ^ (-e) ≤ 2 ^ e * (1 + |y|) ^ e * (1 + |r|) ^ (-e) := by
  have h1 : (1 + |r|) ≤ 2 * (1 + |y|) * (1 + |t / 2|) := by
    have : |r| ≤ |y| + |t| := by
      rcases ht with h | h
      · rw [h]
        have e : r = (y + r) + (-y) := by ring
        have := abs_add_le (y + r) (-y)
        rw [abs_neg, ← e] at this; linarith
      · rw [h]
        have e : r = -(y - r) + y := by ring
        have := abs_add_le (-(y - r)) y
        rw [abs_neg, ← e] at this; linarith
    rw [abs_div, abs_two]
    nlinarith [abs_nonneg y, abs_nonneg t]
  have hpos : 0 < 1 + |t / 2| := by positivity
  rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
    ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  rw [inv_mul_le_iff₀ (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  · exact Real.rpow_le_rpow (by positivity) (by linarith) he
