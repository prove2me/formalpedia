-- Prove2me | solution 1 for Mata2024.Bridges.exponentialLinearMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:34:59.303342+00:00
-- url     : https://prove2.me/submissions/02d7580e-b85f-49f2-a32e-9e3f1f16c791

import Mathlib
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (r : ℝ) (hr : 0 < r) :
    (∫⁻ t : ℝ, 1 + ENNReal.ofReal t ∂expMeasure r) = 1+ENNReal.ofReal r⁻¹ := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have H : (∫⁻ t, ENNReal.ofReal t ∂expMeasure r) = ENNReal.ofReal r⁻¹ := by
    change (∫⁻ t, ENNReal.ofReal t ∂volume.withDensity (exponentialPDF r)) = _
    have hp : Measurable (exponentialPDF r) :=
      ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal r)
    rw [lintegral_withDensity_eq_lintegral_mul volume hp ENNReal.measurable_ofReal]
    have h (t : ℝ) : exponentialPDF r t * ENNReal.ofReal t =
        ENNReal.ofReal r⁻¹ * gammaPDF 2 r t := by
      by_cases ht : 0 ≤ t
      · rw [exponentialPDF_of_nonneg ht,gammaPDF_of_nonneg ht,Real.Gamma_two]
        norm_num
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
      · rw [exponentialPDF_of_neg (lt_of_not_ge ht),gammaPDF_of_neg (lt_of_not_ge ht)]
        simp
    simp_rw [Pi.mul_apply,h]
    have hp2 : Measurable (gammaPDF 2 r) :=
      ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal 2 r)
    rw [lintegral_const_mul _ hp2,lintegral_gammaPDF_eq_one (by norm_num) hr,mul_one]
  rw [lintegral_add_left measurable_const,H,lintegral_const,measure_univ,mul_one]
