-- Prove2me | solution 1 for Kyprianou.Ch05.exponentialLifetimeMeasureV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:38:05.853203+00:00
-- url     : https://prove2.me/submissions/30119cdf-405f-4973-8d9c-207af098834c

import Mathlib.Tactic.Ring
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (alpha : ℝ) (ha : 0 < alpha) :
    ∃ Q : Measure (WithTop NNReal), IsProbabilityMeasure Q ∧
      ∀ t : NNReal, Q (Ioi (t : WithTop NNReal)) =
        ENNReal.ofReal (Real.exp (-alpha*(t : ℝ)))  := by
  have : IsProbabilityMeasure (expMeasure alpha) := isProbabilityMeasure_expMeasure ha
  let f : ℝ → WithTop NNReal := fun z => (z.toNNReal : WithTop NNReal)
  have hf : Measurable f := by fun_prop
  let Q := (expMeasure alpha).map f
  refine ⟨Q,Measure.isProbabilityMeasure_map hf.aemeasurable,?_⟩
  intro t
  have he : f ⁻¹' Ioi (t : WithTop NNReal) = Ioi (t : ℝ) := by
    ext z
    change (t : WithTop NNReal) < (z.toNNReal : WithTop NNReal) ↔ (t : ℝ) < z
    rw [WithTop.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal']
    exact lt_max_iff.trans (or_iff_left_of_imp fun h => (not_lt_of_ge (NNReal.coe_nonneg t) h).elim)
  change ((expMeasure alpha).map f) (Ioi (t : WithTop NNReal)) = _
  calc
    _ = expMeasure alpha (Ioi (t : ℝ)) := (Measure.map_apply hf measurableSet_Ioi).trans (congrArg (expMeasure alpha) he)
    _ = _ := by
      rw [← compl_Iic,
        measure_compl measurableSet_Iic (measure_ne_top _ _),measure_univ,
        ← ofReal_cdf, cdf_expMeasure_eq ha, if_pos (NNReal.coe_nonneg t)]
      have hnon : 0 ≤ 1 - Real.exp (-(alpha*(t : ℝ))) := sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (NNReal.coe_nonneg t))))
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub 1 hnon]
      congr 1
      ring
