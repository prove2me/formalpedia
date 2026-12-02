-- Prove2me | solution 1 for InfoRelaxTS.Gap.eq_51_beta_max_mean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:05:58.940849+00:00
-- url     : https://prove2.me/submissions/c35d0cc0-4499-42dc-8ac0-4640c4e762f4

import Mathlib

open MeasureTheory ProbabilityTheory Set
namespace InfoRelaxTS.Gap

lemma betaPDFReal_nonneg' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    0 ≤ betaPDFReal α β x := by
  by_cases h : 0 < x ∧ x < 1
  · exact (betaPDFReal_pos h.1 h.2 hα hβ).le
  · rw [betaPDFReal, if_neg h]

lemma integrable_betaPDFReal' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Integrable (betaPDFReal α β) := by
  have := integrable_toReal_of_lintegral_ne_top (μ := volume) (f := betaPDF α β)
    (measurable_betaPDFReal α β).ennreal_ofReal.aemeasurable
    (by rw [lintegral_betaPDF_eq_one hα hβ]; exact ENNReal.one_ne_top)
  refine this.congr (ae_of_all _ fun x => ?_)
  simp only [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg' hα hβ x)]

lemma integral_betaMeasure' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (g : ℝ → ℝ) :
    ∫ x, g x ∂betaMeasure α β = ∫ x, betaPDFReal α β x * g x := by
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul (f := betaPDF α β)
    (measurable_betaPDFReal α β).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  congr 1; funext x
  simp only [betaPDF, ENNReal.toReal_ofReal (betaPDFReal_nonneg' hα hβ x), smul_eq_mul]

lemma cdf_betaMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℝ) :
    cdf (betaMeasure α β) lam = ∫ x in Iic lam, betaPDFReal α β x := by
  have := isProbabilityMeasureBeta hα hβ
  rw [cdf_eq_real, measureReal_def, betaMeasure, withDensity_apply _ measurableSet_Iic]
  simp only [betaPDF]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_betaPDFReal' hα hβ).integrableOn
    (ae_of_all _ fun x => betaPDFReal_nonneg' hα hβ x),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun x _ => betaPDFReal_nonneg' hα hβ x)]

lemma beta_add_one_left {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    beta (α + 1) β = α / (α + β) * beta α β := by
  unfold beta
  rw [Real.Gamma_add_one hα.ne', show α + 1 + β = (α + β) + 1 by ring,
    Real.Gamma_add_one (by linarith : α + β ≠ 0)]
  have h1 := (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have h2 : α + β ≠ 0 := by linarith
  field_simp

/-- `x · p_{α,β}(x) = α/(α+β) · p_{α+1,β}(x)`. -/
lemma mul_betaPDFReal {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    x * betaPDFReal α β x = α / (α + β) * betaPDFReal (α + 1) β x := by
  unfold betaPDFReal
  split_ifs with h
  · rw [beta_add_one_left hα hβ, show α + 1 - 1 = (α - 1) + 1 by ring,
      Real.rpow_add_one h.1.ne']
    have := beta_pos hα hβ
    have h2 : α + β ≠ 0 := by linarith
    field_simp
  · ring

end InfoRelaxTS.Gap

open MeasureTheory ProbabilityTheory Set InfoRelaxTS.Gap

/-- Paper eq. (51): for `µ ∼ Beta(α, β)`,
`E[max(µ, λ)] = λ F_{α,β}(λ) + α/(α+β) (1 - F_{α+1,β}(λ))`. -/
theorem solution (α β lam : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x, max x lam ∂betaMeasure α β =
      lam * cdf (betaMeasure α β) lam
        + α / (α + β) * (1 - cdf (betaMeasure (α + 1) β) lam) := by
  have hα1 : 0 < α + 1 := by linarith
  rw [integral_betaMeasure' hα hβ, cdf_betaMeasure hα hβ, cdf_betaMeasure hα1 hβ]
  have hsplit : (fun x => betaPDFReal α β x * max x lam) = fun x =>
      (Iic lam).indicator (fun x => lam * betaPDFReal α β x) x +
        (Ioi lam).indicator (fun x => α / (α + β) * betaPDFReal (α + 1) β x) x := by
    funext x
    by_cases hx : x ≤ lam
    · rw [indicator_of_mem (by simpa using hx), indicator_of_notMem (by simpa using hx),
        max_eq_right hx]; ring
    · push Not at hx
      rw [indicator_of_notMem (by simpa using hx), indicator_of_mem (by simpa using hx),
        max_eq_left hx.le, ← mul_betaPDFReal hα hβ]; ring
  have hp := integrable_betaPDFReal' hα hβ
  have hp1 := integrable_betaPDFReal' hα1 hβ
  rw [hsplit, integral_add ((hp.const_mul lam).indicator measurableSet_Iic)
    ((hp1.const_mul _).indicator measurableSet_Ioi), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, integral_const_mul, integral_const_mul]
  have htot : ∫ x, betaPDFReal (α + 1) β x = 1 := by
    have := isProbabilityMeasureBeta hα1 hβ
    have := integral_betaMeasure' hα1 hβ (fun _ => 1)
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at this
    exact this.symm
  have hcompl := integral_add_compl (μ := volume) (measurableSet_Iic (a := lam)) hp1
  rw [compl_Iic, htot] at hcompl
  rw [show ∫ x in Ioi lam, betaPDFReal (α + 1) β x = 1 - ∫ x in Iic lam, betaPDFReal (α + 1) β x
    by linarith]

