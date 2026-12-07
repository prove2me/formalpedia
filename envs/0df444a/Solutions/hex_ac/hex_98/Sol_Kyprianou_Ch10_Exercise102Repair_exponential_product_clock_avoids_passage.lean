-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.exponential_product_clock_avoids_passage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:20:59.841619+00:00
-- url     : https://prove2.me/submissions/f84dcd44-7088-4c4d-8371-2fe46ed40e7d

import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Prod
import Theorems.hex_a1.hex_13.Thm_Kyprianou_Ch09_McKean_exponentialClockNoFiniteAtoms
import Theorems.hex_6a.hex_a1.Thm_AvramDividend_Classical_avram_ws01e_b_exp_clock_toNNReal_strict_tail

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (q : ℝ) (hq : 0 < q)
    (τ : Ω → ℝ≥0∞) (hτ : Measurable τ) :
    ∀ᵐ p : Ω × ℝ ∂ P.prod (expMeasure q), (p.2.toNNReal : ℝ≥0∞) ≠ τ p.1 := by
  let T : ℝ → ℝ≥0∞ := fun r => r.toNNReal
  let E := expMeasure q
  letI : IsProbabilityMeasure E := isProbabilityMeasure_expMeasure hq
  have hT : Measurable T := ENNReal.continuous_coe.measurable.comp continuous_real_toNNReal.measurable
  have hProb : IsProbabilityMeasure (E.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  have hTail (a : ℝ≥0) : (E.map T) (Ioi (a : ℝ≥0∞)) =
      ENNReal.ofReal (Real.exp (-q*(a : ℝ))) := by
    rw [Measure.map_apply hT measurableSet_Ioi]
    have hR : T ⁻¹' Ioi (a : ℝ≥0∞) = {r : ℝ | a < r.toNNReal} := by
      ext r
      simp [T]
    rw [hR]
    simpa [E,neg_mul] using AvramDividend.Classical.avram_ws01e_b_exp_clock_toNNReal_strict_tail q hq a
  apply (Measure.ae_prod_iff_ae_ae ((measurableSet_eq_fun (hT.comp measurable_snd) (hτ.comp measurable_fst)).compl)).mpr
  exact Eventually.of_forall fun w => by
    change ∀ᵐ t : ℝ ∂E, T t ≠ τ w
    by_cases h : τ w = ⊤
    · exact Eventually.of_forall (fun t => by
        rw [h]
        exact ENNReal.coe_ne_top)
    · rw [ae_iff]
      have hAtom := @Kyprianou.Ch09.McKean.exponentialClockNoFiniteAtoms (E.map T) hProb q hTail (τ w).toNNReal
      have hSet : ({((τ w).toNNReal : ℝ≥0∞)} : Set ℝ≥0∞) = {τ w} :=
        congrArg singleton (ENNReal.coe_toNNReal h)
      have H : (E.map T) {τ w} = 0 := hSet ▸ hAtom
      rw [Measure.map_apply hT (measurableSet_singleton _)] at H
      simpa only [preimage,mem_singleton_iff,not_not] using H
