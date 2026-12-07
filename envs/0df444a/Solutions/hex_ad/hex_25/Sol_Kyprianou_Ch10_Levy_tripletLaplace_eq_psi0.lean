-- Prove2me | solution 1 for Kyprianou.Ch10.Levy.tripletLaplace_eq_psi0
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T01:29:54.555226+00:00
-- url     : https://prove2.me/submissions/d18b7b86-fa62-4ceb-81ea-cb3bd8369ce5

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (T : Kyprianou.Ch10.Mechanism.Parameters) (σ : ℝ)
    (hσ : σ ^ 2 = (T.gaussianVariance : ℝ)) (θ : ℝ≥0) :
    Kyprianou.Ch08.tripletLaplace T.drift σ ((T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) (θ : ℝ) =
      Kyprianou.Ch10.Mechanism.psi T θ + (T.killing : ℝ) := by
  let f (z : ℝ) := Real.exp ((θ : ℝ) * z) - 1 - (if -1 < z then (θ : ℝ) * z else 0)
  have hf : Measurable f := by
    refine ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).sub measurable_const).sub ?_
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.mul measurable_id) measurable_const
  have E : (∫ z, f z ∂(T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) =
      ∫ z, Kyprianou.Ch10.Mechanism.jumpIntegrand θ z ∂T.jumps := by
    rw [integral_map measurable_neg.aemeasurable hf.aestronglyMeasurable]
    have hm : Measurable ((↑) : ℝ≥0 → ℝ) := measurable_subtype_coe
    rw [integral_map (μ := T.jumps) hm.aemeasurable
      (f := fun z => f (-z)) (hf.comp measurable_neg).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with z
    have hz : -1 < -(z : ℝ) ↔ z < 1 := by
      rw [neg_lt_neg_iff]
      exact_mod_cast (Iff.rfl : z < (1 : ℝ≥0) ↔ z < 1)
    simp only [f, Kyprianou.Ch10.Mechanism.jumpIntegrand, hz, mul_neg,neg_mul]
    by_cases h : z < 1 <;> simp [h] <;> ring
  unfold Kyprianou.Ch08.tripletLaplace Kyprianou.Ch10.Mechanism.psi
  change -T.drift * (θ : ℝ) + σ ^ 2 * (θ : ℝ) ^ 2 / 2 +
    (∫ z, f z ∂(T.jumps.map ((↑) : ℝ≥0 → ℝ)).map Neg.neg) = _
  rw [E,hσ]
  ring
