-- Prove2me | solution 1 for MathlibGap.abs_intervalIntegral_cos_le_of_deriv_ge
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T16:17:44.732537+00:00
-- url     : https://prove2.me/submissions/a6f611ad-edc4-466d-9dd8-893666deab6a

import Mathlib

/-!
First-derivative test for oscillatory integrals (the integral form of the Kuzmin–Landau bound):
if `φ' ≥ λ > 0` and `φ'' ≥ 0` on `[a, b]`, then `|∫_a^b cos φ| ≤ 2/λ`. Proof by integration by parts.
-/

open MeasureTheory Real

namespace FdtProof

lemma fdt {φ φ' φ'' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hc : ContinuousOn φ'' (Set.Icc a b))
    (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ φ'' x)
    (hl : ∀ x ∈ Set.Icc a b, lam ≤ φ' x) :
    |∫ x in a..b, Real.cos (φ x)| ≤ 2 / lam := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hpos : ∀ x ∈ Set.Icc a b, 0 < φ' x := fun x hx => hlam.trans_le (hl x hx)
  set u : ℝ → ℝ := fun x => (φ' x)⁻¹ with hu_def
  set u' : ℝ → ℝ := fun x => -(φ'' x) / φ' x ^ 2 with hu'_def
  have hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u' x) x := by
    intro x hx; rw [huIcc] at hx
    have := (hasDerivAt_inv (hpos x hx).ne').comp x (hφ' x hx)
    refine this.congr_deriv ?_
    simp only [hu'_def]; field_simp
  have hv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun x => Real.sin (φ x)) (Real.cos (φ x) * φ' x) x := by
    intro x hx; rw [huIcc] at hx
    exact (hφ x hx).sin
  have hφ'c : ContinuousOn φ' (Set.Icc a b) := fun x hx =>
    (hφ' x hx).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Set.Icc a b) := fun x hx =>
    (hφ x hx).continuousAt.continuousWithinAt
  have hu'i : IntervalIntegrable u' volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]
    exact (hc.neg).div (hφ'c.pow 2) fun x hx => pow_ne_zero 2 (hpos x hx).ne'
  have hv'i : IntervalIntegrable (fun x => Real.cos (φ x) * φ' x) volume a b := by
    apply ContinuousOn.intervalIntegrable; rw [huIcc]
    exact (Real.continuous_cos.comp_continuousOn hφc).mul hφ'c
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'i hv'i
  have hcongr : ∫ x in a..b, Real.cos (φ x) =
      ∫ x in a..b, u x * (Real.cos (φ x) * φ' x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [huIcc] at hx
    simp only [hu_def]
    field_simp [(hpos x hx).ne']
  have hftc : ∫ x in a..b, u' x = u b - u a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hu hu'i
  have hu'n : ∀ x ∈ Set.Icc a b, u' x ≤ 0 := by
    intro x hx; simp only [hu'_def]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (h0 x hx)) (sq_nonneg _)
  have hI : |∫ x in a..b, u' x * Real.sin (φ x)| ≤ u a - u b := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have hm : ∫ x in a..b, |u' x * Real.sin (φ x)| ≤ ∫ x in a..b, -u' x := by
      refine intervalIntegral.integral_mono_on hab ?_ hu'i.neg ?_
      · apply ContinuousOn.intervalIntegrable; rw [huIcc]
        refine (ContinuousOn.mul ?_ (Real.continuous_sin.comp_continuousOn hφc)).abs
        exact (hc.neg).div (hφ'c.pow 2) fun x hx => pow_ne_zero 2 (hpos x hx).ne'
      · intro x hx
        rw [abs_mul, abs_of_nonpos (hu'n x hx)]
        nlinarith [Real.abs_sin_le_one (φ x), hu'n x hx]
    rw [intervalIntegral.integral_neg, hftc] at hm
    linarith
  have hua : 0 < u a := inv_pos.2 (hpos a ⟨le_rfl, hab⟩)
  have hub : 0 < u b := inv_pos.2 (hpos b ⟨hab, le_rfl⟩)
  have hua' : u a ≤ 1 / lam := by
    simp only [hu_def, one_div]
    exact inv_anti₀ hlam (hl a ⟨le_rfl, hab⟩)
  rw [hcongr, hibp]
  have h1 : |u b * Real.sin (φ b)| ≤ u b := by
    rw [abs_mul, abs_of_pos hub]; nlinarith [Real.abs_sin_le_one (φ b)]
  have h2 : |u a * Real.sin (φ a)| ≤ u a := by
    rw [abs_mul, abs_of_pos hua]; nlinarith [Real.abs_sin_le_one (φ a)]
  calc _ ≤ |u b * Real.sin (φ b)| + |u a * Real.sin (φ a)| +
        |∫ x in a..b, u' x * Real.sin (φ x)| := by
          have := abs_sub (u b * Real.sin (φ b) - u a * Real.sin (φ a))
            (∫ x in a..b, u' x * Real.sin (φ x))
          have := abs_sub (u b * Real.sin (φ b)) (u a * Real.sin (φ a))
          linarith
    _ ≤ 2 * u a := by linarith
    _ ≤ 2 / lam := by rw [show 2 / lam = 2 * (1 / lam) by ring]; linarith


end FdtProof

theorem solution {φ φ' φ'' : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hc : ContinuousOn φ'' (Set.Icc a b))
    (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ φ'' x)
    (hl : ∀ x ∈ Set.Icc a b, lam ≤ φ' x) :
    |∫ x in a..b, Real.cos (φ x)| ≤ 2 / lam :=
  FdtProof.fdt hab hlam hφ hφ' hc h0 hl
