-- Prove2me | solution 1 for ratioLaplaceLawEqualsNormalisedDiscountedBivariatePotentialV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T13:30:11.13108+00:00
-- url     : https://prove2.me/submissions/ed8df996-4d9c-4397-9222-0fe54376991c

import Theorems.hex_2a.hex_b4.Thm_Kyprianou_Ch05_bivariateMeasureEqOfLaplaceV1
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (mu U : Measure (ℝ × ℝ)) [IsFiniteMeasure mu]
    (hmu : ∀ᵐ z ∂mu, 0 ≤ z.1 ∧ 0 ≤ z.2)
    (p : ℝ) (hp : 0 < p)
    (kappa : ℝ → ℝ → ℝ) (hk : 0 < kappa p 0)
    (hU : ∀ a b : ℝ, 0 < a → 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂U) =
        (ENNReal.ofReal (kappa a b))⁻¹)
    (hRatio : ∀ a b : ℝ, 0 < a → 0 < b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂mu) =
        ENNReal.ofReal (kappa p 0) * (ENNReal.ofReal (kappa (p+a) b))⁻¹) :
    mu = ENNReal.ofReal (kappa p 0) •
      U.withDensity (fun z => ENNReal.ofReal (Real.exp (-p*z.1))) := by
  let c := ENNReal.ofReal (kappa p 0)
  let f (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-p*z.1))
  let V := U.withDensity f
  let ν := c • V
  have hf : Measurable f := by fun_prop
  have hVm : V univ = c⁻¹ := by
    change U.withDensity f univ = _
    rw [withDensity_apply f MeasurableSet.univ,Measure.restrict_univ]
    simpa [f,c] using hU p 0 hp le_rfl
  have hν : ν univ = 1 := by
    change (c • V) univ = 1
    rw [Measure.smul_apply,smul_eq_mul,hVm]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hk) ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.one_lt_top⟩
  change mu = ν
  apply Kyprianou.Ch05.bivariateMeasureEqOfLaplaceV1 mu ν hmu
  intro a b ha hb
  let g (z : ℝ × ℝ) := ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))
  have hg : Measurable g := by fun_prop
  rw [hRatio a b ha hb]
  change c * (ENNReal.ofReal (kappa (p+a) b))⁻¹ = ∫⁻ z, g z ∂(c • U.withDensity f)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_withDensity_eq_lintegral_mul U hf hg,← hU (p+a) b (add_pos hp ha) hb.le]
  congr 1
  apply lintegral_congr
  intro z
  simp only [Pi.mul_apply, f, g]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add]
  congr 2
  ring
