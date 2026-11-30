-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_5_3_timer_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:53:32.590798+00:00
-- url     : https://prove2.me/submissions/f6729fb7-5039-4663-9581-889bfc638c80

import Mathlib
import Theorems.hex_d6.hex_5e.Thm_MultiAccessLogspace_Halting_lemma_3_4

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (H : Fin (2 ^ m) → Ω → ℕ∞)
    (hmeas : ∀ i, Measurable (H i))
    (hindep : iIndepFun H P)
    (hident : ∀ i j, IdentDistrib (H i) (H j) P P)
    (hmass : ∀ i, ∀ h : ℕ, 1 ≤ h → h ≤ m + 4 → P {ω | H i ω = (h : ℕ∞)} = (2 : ℝ≥0∞)⁻¹ ^ h) :
    P {ω | ¬ MultiAccessLogspace.Halting.IsHyporulerENat (m + 5) (m + 4)
      (List.ofFn fun i => H i ω)} ≤ 1 / 8 := by
  refine (MultiAccessLogspace.Halting.lemma_3_4 P (m + 4) (m + 5) (2 ^ m) (by omega) H hmeas hindep
    hident hmass).trans (le_of_eq ?_)
  have e : (m + 5 - 1) = m + 4 := by omega
  rw [e, ← two_mul]
  push_cast
  rw [pow_add, ← mul_assoc, mul_comm ((2:ℝ≥0∞) ^ m), mul_assoc, ← mul_assoc ((2:ℝ≥0∞) ^ m),
    ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  rw [← ENNReal.inv_pow, one_div, show (2:ℝ≥0∞) ^ 4 = 2 * 8 by norm_num,
    ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
