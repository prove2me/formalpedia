-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_7_conditional_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:03:42.584796+00:00
-- url     : https://prove2.me/submissions/bde1797c-8d61-4b79-b289-777e598382f4

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (H : Ω → ℕ)
    (hH : Measurable H) (δ : ℝ≥0∞) (hδ0 : 0 < δ) (hδ : δ ≤ 2⁻¹) (d : ℕ)
    (htail : ∀ h ≤ d + 1, P {ω | h ≤ H ω} = δ ^ h) :
    P[{ω | d + 1 ≤ H ω} | {ω | d ≤ H ω}] = δ := by
  have hδtop : δ ≠ ⊤ := ne_top_of_le_ne_top (by simp) hδ
  have hs : MeasurableSet {ω | d ≤ H ω} := measurableSet_le measurable_const hH
  rw [ProbabilityTheory.cond_apply hs]
  have hsub : {ω | d ≤ H ω} ∩ {ω | d + 1 ≤ H ω} = {ω | d + 1 ≤ H ω} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; omega
  rw [hsub, htail d (by omega), htail (d + 1) le_rfl, pow_succ, ← mul_assoc,
    ENNReal.inv_mul_cancel (pow_ne_zero _ hδ0.ne') (ENNReal.pow_ne_top hδtop), one_mul]
