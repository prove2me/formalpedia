-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_eligible_measure_mass_le_cash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:17:35.755854+00:00
-- url     : https://prove2.me/submissions/46626ef8-4408-48f7-9d25-0345e86a4ac1

import Mathlib
import Theorems.hex_d2.hex_02.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_finite
import Theorems.hex_66.hex_34.Thm_AvramDividend_Classical_avram_locmoll_band_cash_real_discount_integral
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ : ℝ≥0)
    (H : ℝ) (hθ : (θ : ℝ) ≤ H) :
    let S := paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ)
    let μ := (dividendMeasure D ω).restrict S
    let Cash := (∫⁻ t in S, ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω)).toReal
    (μ Set.univ).toReal ≤ Real.exp (q*H) * Cash := by 
  intro S μ Cash
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD ω θ
  obtain ⟨hE,hCash⟩ := avram_locmoll_band_cash_real_discount_integral X x q hq D hD ω θ
  have hs : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  have hdom : ∀ᵐ t ∂μ, (1 : ℝ) ≤ Real.exp (q*H) * Real.exp (-(q*t)) := by
    filter_upwards [ae_restrict_mem hs] with t ht
    rw [← Real.exp_add,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hq (sub_nonneg.mpr (ht.2.trans hθ))])
  have h := integral_mono_ae (integrable_const (1 : ℝ)) (hE.const_mul (Real.exp (q*H))) hdom
  rw [integral_const_mul,hCash,integral_const] at h
  simpa only [Measure.real_def,smul_eq_mul,mul_one] using h
