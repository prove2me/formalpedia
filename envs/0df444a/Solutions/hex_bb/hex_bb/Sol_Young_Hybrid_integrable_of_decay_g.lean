-- Prove2me | solution 1 for Young.Hybrid.integrable_of_decay_g
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:41:34.781786+00:00
-- url     : https://prove2.me/submissions/1678b7d4-5472-4e8f-8937-ed1f3166903e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Mathlib

/-!
# Contour shifts against the Gaussian Mellin weight (Theorem 1.5, stages D and E)

`gauss_shift`: let `σ₀ < s₀ < σ₁` (with `s₀` real) and `Z = E/(s - s₀) + F` on an open set
containing the closed strip `σ₀ ≤ Re s ≤ σ₁`, with `E, F` holomorphic there and
`‖Z(s)‖ ≤ K (1 + |Im s|)^A` on the strip for `|Im s| ≥ 1`. Then
`∫ w̃(σ₁ + iy) X^{σ₁+iy} Z(σ₁ + iy) dy = 2π w̃(s₀) X^{s₀} E(s₀) + ∫ w̃(σ₀ + iy) X^{σ₀+iy} Z(σ₀ + iy) dy`.

Only polynomial growth of `Z` is needed, because `|w̃(σ + iy)| ≍ exp((σ² - y²)/4)`.
-/

open MeasureTheory Set Complex Filter Topology

namespace Young.Hybrid












end Young.Hybrid



open MeasureTheory Set Complex Filter Topology
open Young
open Young.Hybrid

open MeasureTheory Filter Set in
theorem solution {g : ℝ → ℂ} (hg : Continuous g) {K : ℝ} {p : ℕ} (hp : 2 ≤ p)
    (h : ∀ y, ‖g y‖ * (1 + |y|) ^ p ≤ K) : Integrable g := by
  have hint : Integrable fun y : ℝ ↦ K * (1 + ‖y‖) ^ (-(p : ℝ)) := by
    refine (integrable_one_add_norm ?_).const_mul K
    simp only [Module.finrank_self, Nat.cast_one]
    exact_mod_cast (by omega : 1 < p)
  refine hint.mono' hg.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  have hpos : 0 < (1 + |y|) ^ p := by positivity
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ hpos]
  exact h y
