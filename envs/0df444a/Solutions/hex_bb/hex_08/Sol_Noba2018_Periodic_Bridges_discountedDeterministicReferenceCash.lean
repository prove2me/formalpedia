-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.discountedDeterministicReferenceCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:20:30.359239+00:00
-- url     : https://prove2.me/submissions/9bdad4cf-0fdc-42b0-8443-7ab567ce483b

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Ring

open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem solution (q c x : ℝ) (hq : 0 < q) (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-(q*t))) ∂
      (ENNReal.ofReal x • Measure.dirac 0 +
        ENNReal.ofReal c • volume.restrict (Ioi 0))) = ENNReal.ofReal (x+c/q) := by
  let f : ℝ → ℝ := fun t => Real.exp (-(q*t))
  have hm : Measurable f := by fun_prop
  have he (t : ℝ) : f t = Real.exp ((-q)*t) := by simp [f]
  have hi : IntegrableOn f (Ioi 0) := by
    change IntegrableOn (fun t => Real.exp (-(q*t))) (Ioi 0)
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hq) (0 : ℝ)
  have heval : ∫ t in Ioi (0 : ℝ), f t = 1/q := by
    simp only [he, integral_exp_mul_Ioi (neg_neg_of_pos hq), mul_zero,
      Real.exp_zero, div_neg, neg_div, neg_neg]
  have hl : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (f t) = ENNReal.ofReal (1/q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    · rw [heval]
    · exact Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  change ∫⁻ t, ENNReal.ofReal (f t) ∂_ = _
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, hl,
    lintegral_dirac' _ hm.ennreal_ofReal]
  simp only [f, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add hx (mul_nonneg hc (one_div_nonneg.mpr hq.le))]
  congr 1
  ring
