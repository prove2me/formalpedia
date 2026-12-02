-- Prove2me | solution 1 for KallMayerSLP.CondExp.rho_sic_eq
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:02:01.570696+00:00
-- url     : https://prove2.me/submissions/1e67ed44-0b8d-4b33-a4fc-cd41d298e6c9

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib
import Definitions.hex_8b.hex_b2.Def_KallMayerSLP_CondExp_rhoCexp
import Definitions.hex_21.hex_cd.Def_KallMayerSLP_CondExp_rhoSicMinus

open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory ProbabilityTheory KallMayerSLP.CondExp


theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ϑ : Ω → ℝ) (hϑ : Measurable ϑ) (hint : Integrable ϑ μ) :
    rhoSicMinus μ ϑ = -∫ s in Set.Iic (0 : ℝ), s ∂(μ.map ϑ) ∧
      rhoSicMinus μ ϑ = rhoCexp μ ϑ * μ.real {ω | ϑ ω < 0} := by
  have hle : MeasurableSet {ω | ϑ ω ≤ 0} := measurableSet_le hϑ measurable_const
  have hlt : MeasurableSet {ω | ϑ ω < 0} := measurableSet_lt hϑ measurable_const
  have hnegative : rhoSicMinus μ ϑ = ∫ ω in {ω | ϑ ω < 0}, -ϑ ω ∂μ := by
    unfold rhoSicMinus
    rw [← integral_indicator hlt]
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases h : ϑ ω < 0
    · simp [Set.indicator_apply, h, max_eq_left (le_of_lt (neg_pos.mpr h))]
    · simp [Set.indicator_apply, h, max_eq_right (neg_nonpos.mpr (le_of_not_gt h))]
  constructor
  · rw [setIntegral_map (μ := μ) (g := ϑ) (f := fun s : ℝ => s)
      (s := Set.Iic (0 : ℝ)) measurableSet_Iic
      measurable_id.aestronglyMeasurable hϑ.aemeasurable]
    change rhoSicMinus μ ϑ = -(∫ ω in {ω | ϑ ω ≤ 0}, ϑ ω ∂μ)
    rw [← integral_neg, ← integral_indicator hle]
    unfold rhoSicMinus
    apply integral_congr_ae
    filter_upwards [] with ω
    by_cases h : ϑ ω ≤ 0
    · simp [Set.indicator_apply, h, max_eq_left (neg_nonneg.mpr h)]
    · simp [Set.indicator_apply, h, max_eq_right (neg_nonpos.mpr (le_of_lt (lt_of_not_ge h)))]
  · by_cases hmass : 0 < μ.real {ω | ϑ ω < 0}
    · rw [rhoCexp, if_pos hmass, div_mul_cancel₀ _ (ne_of_gt hmass)]
      exact hnegative
    · have hm0 : μ.real {ω | ϑ ω < 0} = 0 :=
        le_antisymm (le_of_not_gt hmass) measureReal_nonneg
      have hzero : μ.restrict {ω | ϑ ω < 0} = 0 :=
        Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff).mp hm0)
      rw [rhoCexp, if_neg hmass, zero_mul, hnegative, hzero, integral_zero_measure]
