-- Prove2me | solution 1 for Young.Hybrid.Gamma_horiz
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:03.491915+00:00
-- url     : https://prove2.me/submissions/6d56b49c-1ba0-4462-a4a3-75688926ccaf

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_ab.hex_c1.Thm_Young_Hybrid_differentiableOn_digamma_rhp
import Theorems.hex_1e.hex_55.Thm_Young_Hybrid_hasDerivAt_Gamma_rhp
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













theorem continuous_digamma_horiz (b : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (fun x : ℝ ↦ Complex.digamma (x + b * Complex.I)) (Set.Ici a₀) := by
  refine (differentiableOn_digamma_rhp.continuousOn).comp (by fun_prop) fun x hx ↦ ?_
  show 0 < ((x : ℂ) + b * Complex.I).re
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  exact ha₀.trans_le hx





/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

/-- `Γ` along a horizontal segment: `Γ(a + ib) = Γ(a' + ib) exp(∫_{a'}^{a} ψ(x + ib) dx)`. -/
theorem solution (b : ℝ) {a a' : ℝ} (ha' : 0 < a') (haa : a' ≤ a) :
    Complex.Gamma (a + b * Complex.I) = Complex.Gamma (a' + b * Complex.I) *
      Complex.exp (∫ x in a'..a, Complex.digamma (x + b * Complex.I)) := by
  set F : ℝ → ℂ := fun x ↦ Complex.digamma (x + b * Complex.I) with hF
  have hre : ∀ x : ℝ, ((x : ℂ) + b * Complex.I).re = x := by intro x; simp
  have hFc : ContinuousOn F (Set.Ici a') := continuous_digamma_horiz b ha'
  set G : ℝ → ℂ := fun x ↦ Complex.Gamma (x + b * Complex.I) * Complex.exp (-∫ t in a'..x, F t)
  have hint : ∀ x ∈ Set.Ici a', HasDerivAt (fun u ↦ ∫ t in a'..u, F t) (F x) x := by
    intro x hx
    have hx' : 0 < x := ha'.trans_le hx
    refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
    · refine (hFc.mono ?_).intervalIntegrable
      intro t ht
      rcases le_total a' x with h | h
      · rw [Set.uIcc_of_le h] at ht; exact ht.1
      · rw [Set.uIcc_of_ge h] at ht; exact hx.trans ht.1
    · refine (ContinuousOn.stronglyMeasurableAtFilter (s := Set.Ioi 0) isOpen_Ioi ?_ x hx')
      refine (differentiableOn_digamma_rhp.continuousOn).comp (by fun_prop) fun t ht ↦ ?_
      show 0 < ((t : ℂ) + b * Complex.I).re
      rw [hre]; exact ht
    · refine ((differentiableOn_digamma_rhp.continuousOn).continuousAt
        (isOpen_rhp.mem_nhds ?_)).comp (by fun_prop)
      show 0 < ((x : ℂ) + b * Complex.I).re
      rw [hre]; exact hx'
  have hG : ∀ x ∈ Set.Ici a', HasDerivAt G 0 x := by
    intro x hx
    have hx' : 0 < x := ha'.trans_le hx
    have h1 : HasDerivAt (fun u : ℝ ↦ Complex.Gamma (u + b * Complex.I))
        (Complex.digamma (x + b * Complex.I) * Complex.Gamma (x + b * Complex.I)) x := by
      have := (hasDerivAt_Gamma_rhp (s := (x : ℂ) + b * Complex.I) (by rw [hre]; exact hx')).comp
        (x : ℂ) ((hasDerivAt_id (x : ℂ)).add_const (b * Complex.I))
      simpa using this.comp_ofReal
    have h2 := ((hint x hx).neg).cexp
    convert h1.mul h2 using 1
    all_goals first | rfl | (simp only [hF]; ring)
  have hconst := constant_of_has_deriv_right_zero (f := G) (a := a') (b := a)
    (fun x hx ↦ (hG x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hG x hx.1).hasDerivWithinAt) a ⟨haa, le_rfl⟩
  simp only [G, intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
