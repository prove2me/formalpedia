-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_cash_real_discount_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:38:26.42785+00:00
-- url     : https://prove2.me/submissions/84a52259-26a0-4cfd-bd1e-0101d2002bbe

import Mathlib
import Theorems.hex_d2.hex_02.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_finite
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ) (hq : 0 ≤ q)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (H : ℝ≥0) :
    let μ := (dividendMeasure D ω).restrict
      (paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ))
    let E : ℝ → ℝ := fun t => Real.exp (-(q * t))
    Integrable E μ ∧ (∫ t, E t ∂μ) =
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal := by 
  dsimp only
  let S := paymentTimes (ruinTime X x D ω) ∩ Iic (H : ℝ)
  let μ := (dividendMeasure D ω).restrict S
  haveI : IsFiniteMeasure μ := avram_locmoll_band_eligible_measure_finite X x q D hD ω H
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  have hE : Measurable (fun t : ℝ => Real.exp (-(q * t))) := by fun_prop
  constructor
  · refine (integrable_const (1 : ℝ)).mono' hE.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with t ht
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq ht.1.1))
  · exact integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun t => (Real.exp_pos _).le)) hE.aestronglyMeasurable
