-- Prove2me | solution 1 for Noba2018.Periodic.expDiscountMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:12:05.967484+00:00
-- url     : https://prove2.me/submissions/499e72e4-0433-4abf-b745-dd12423d9646

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-q*y)) ∂expMeasure r) =
      ENNReal.ofReal (r/(q+r)) := by
  let p := r/(q+r)
  have hqr : 0 < q+r := add_pos hq hr
  have hp : 0 ≤ p := div_nonneg hr.le hqr.le
  have hm (s : ℝ) : Measurable (exponentialPDF s) :=
    (measurable_exponentialPDFReal s).ennreal_ofReal
  change (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-q*y))
    ∂volume.withDensity (exponentialPDF r)) = _
  have hg : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-q*y))) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul volume (hm r) hg]
  calc
    _ = ∫⁻ y : ℝ, ENNReal.ofReal p * exponentialPDF (q+r) y := by
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change exponentialPDF r y*ENNReal.ofReal (Real.exp (-q*y)) =
        ENNReal.ofReal p * exponentialPDF (q+r) y
      by_cases hy : 0 ≤ y
      · rw [exponentialPDF_of_nonneg hy,exponentialPDF_of_nonneg hy,
          ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le),
          ← ENNReal.ofReal_mul hp]
        congr 1
        have hE : Real.exp (-(r*y))*Real.exp (-q*y) = Real.exp (-((q+r)*y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [mul_assoc,hE, ← mul_assoc]
        have hcancel : p*(q+r)=r := div_mul_cancel₀ _ hqr.ne'
        rw [hcancel]
      · simp [exponentialPDF_of_neg (lt_of_not_ge hy)]
    _ = _ := by
      rw [lintegral_const_mul _ (hm (q+r)),lintegral_exponentialPDF_eq_one hqr,mul_one]

#print axioms solution
