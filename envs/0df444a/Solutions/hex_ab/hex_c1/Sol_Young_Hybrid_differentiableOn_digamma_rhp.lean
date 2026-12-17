-- Prove2me | solution 1 for Young.Hybrid.differentiableOn_digamma_rhp
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:45:26.374989+00:00
-- url     : https://prove2.me/submissions/5c7186e3-7552-4770-8e38-f78b68825924

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_03.hex_da.Thm_Young_Hybrid_isOpen_rhp
import Mathlib

/-!
# Gauss's limit for the digamma function (Theorem 1.5, stage A1)

Mathlib has Euler's limit `GammaSeq s n → Γ(s)` pointwise. On a vertical strip `a ≤ Re s ≤ b`
with `a > 0` the convergence is uniform, because the error is bounded by the real integral
`∫ |1_{x ≤ n}(1 - x/n)^n - e^{-x}| (x^{a-1} + x^{b-1}) dx` (`norm_GammaSeq_sub_Gamma_le`).
So the derivatives converge too (Weierstrass), and taking logarithmic derivatives gives

* `tendsto_digamma`: `log n - ∑_{j ≤ n} 1/(s + j) → ψ(s)` for `Re s > 0`.
-/

open Filter Topology MeasureTheory Set

namespace Young.Hybrid




































/-! ### The asymptotics `ψ(z) = log z - 1/(2z) + O(|z|⁻²)` -/






















/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/





theorem not_neg_nat_of_re_pos {s : ℂ} (hs : 0 < s.re) : ∀ m : ℕ, s ≠ -m := by
  intro m h
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem differentiableOn_Gamma_rhp : DifferentiableOn ℂ Complex.Gamma rhp := fun s hs ↦
  (Complex.differentiableAt_Gamma s (not_neg_nat_of_re_pos hs)).differentiableWithinAt











/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem solution : DifferentiableOn ℂ Complex.digamma rhp := by
  rw [Complex.digamma_def]
  exact (differentiableOn_Gamma_rhp.deriv isOpen_rhp).div differentiableOn_Gamma_rhp
    fun s hs ↦ Complex.Gamma_ne_zero_of_re_pos hs
