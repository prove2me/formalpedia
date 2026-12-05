-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.discountedAt_eq_posTimeThresholdLIntegralV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:14.509214+00:00
-- url     : https://prove2.me/submissions/a44c3f40-4de1-4ed7-824b-6f6c3a5237ea

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution
    (q : ℝ) (hq : 0 < q) (τ : WithTop ℝ≥0) :
    ENNReal.ofReal (discountedAt q τ / q) =
      ∫⁻ t : ℝ≥0, if τ ≤ (t : WithTop ℝ≥0) then
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0 ∂positiveTimeLebesgue := by
  cases τ with
  | top => simp only [discountedAt, zero_div, ENNReal.ofReal_zero, top_le_iff,
      WithTop.coe_ne_top, if_false, lintegral_zero]
  | coe a =>
    simp only [discountedAt, WithTop.coe_le_coe]
    have hMe : Measurable (fun t : ℝ≥0 => if a ≤ t then
        ENNReal.ofReal (Real.exp (-q * (t : ℝ))) else 0) := by
      refine Measurable.ite measurableSet_Ici ?_ measurable_const
      exact ((measurable_const.mul measurable_coe_nnreal_real).exp).ennreal_ofReal
    rw [positiveTimeLebesgue, lintegral_map hMe measurable_real_toNNReal]
    have heq : (∫⁻ x : ℝ in Ici (0 : ℝ), if a ≤ x.toNNReal then
        ENNReal.ofReal (Real.exp (-q * (x.toNNReal : ℝ))) else 0) =
        ∫⁻ x : ℝ in Ici (a : ℝ), ENNReal.ofReal (Real.exp (-q*x)) := by
      rw [← lintegral_indicator measurableSet_Ici,
        ← lintegral_indicator measurableSet_Ici]
      apply lintegral_congr_ae
      apply Eventually.of_forall
      intro x
      by_cases hx : 0 ≤ x
      · have he : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx
        simp only [indicator_of_mem (mem_Ici.mpr hx), he]
        by_cases ha : (a : ℝ) ≤ x
        · rw [if_pos (by exact_mod_cast (show (a : ℝ) ≤ (x.toNNReal : ℝ) by rwa [he])),
            indicator_of_mem (mem_Ici.mpr ha)]
        · rw [if_neg (fun h => ha (by simpa only [he] using (NNReal.coe_le_coe.mpr h))),
            indicator_of_notMem (show x ∉ Ici (a : ℝ) from ha)]
      · rw [indicator_of_notMem (show x ∉ Ici (0 : ℝ) from hx),
          indicator_of_notMem (show x ∉ Ici (a : ℝ) from fun h =>
            hx (a.coe_nonneg.trans (show (a : ℝ) ≤ x from h)))]
    rw [heq]
    have hI : IntegrableOn (fun x : ℝ => Real.exp (-q*x)) (Ici (a : ℝ)) volume := by
      rw [← Ioi_union_left]
      exact integrableOn_union.mpr
        ⟨integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) (a : ℝ), integrableOn_singleton (hx := by simp)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => Real.exp_nonneg _),
      integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi (neg_lt_zero.mpr hq), neg_div_neg_eq]
