-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_population_real_laplace_continuous_in_parameter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:23:28.683777+00:00
-- url     : https://prove2.me/submissions/5fbb52ac-fc9c-4531-b203-110bf296570a

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution
    (μ : Measure Mass) [IsFiniteMeasure μ] :
    ContinuousOn (fun a : ℝ => ∫ m, (if m = ⊤ then 0 else Real.exp (-(a*m.toReal))) ∂μ) (Ici 0) := by

  intro a ha
  change Tendsto (fun r : ℝ => ∫ m, (if m = ⊤ then 0 else Real.exp (-(r*m.toReal))) ∂μ) _ _
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun _ => 1)
  · exact Eventually.of_forall fun r =>
      (Measurable.ite (measurableSet_singleton (⊤ : Mass)) measurable_const
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul ENNReal.measurable_toReal).neg)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (a := a) (s := Ici (0:ℝ))] with r hr
    filter_upwards with m
    by_cases hm : m = ⊤
    · simp [hm]
    · simp only [if_neg hm,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hr ENNReal.toReal_nonneg))
  · exact integrable_const 1
  · filter_upwards with m
    by_cases hm : m = ⊤
    · simpa only [hm, if_true] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[Ici (0:ℝ)] a) (𝓝 0))
    · have hC : Continuous (fun r : ℝ => Real.exp (-(r*m.toReal))) := by fun_prop
      have hW : Tendsto (fun r : ℝ => Real.exp (-(r*m.toReal))) (𝓝[Ici (0:ℝ)] a)
          (𝓝 (Real.exp (-(a*m.toReal)))) := hC.continuousAt.continuousWithinAt
      simpa only [if_neg hm] using hW
