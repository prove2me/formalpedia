-- Prove2me | solution 3 for AvramDividend.Classical.chat04_countable_shifted_two_sided_survival_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:51:27.569293+00:00
-- url     : https://prove2.me/submissions/3233c9b6-977a-44ea-acea-9bf0f70415c7

import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_a4.hex_84.Thm_AvramDividend_Classical_chat04_countable_shifted_future_reserve_survival_measurable
import Theorems.hex_43.hex_d4.Thm_AvramDividend_Classical_chat04_countable_shifted_future_reserve_upper_survival_measurable

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
theorem solution
    (τ : ℕ → ℝ≥0) (T : ℝ≥0) (a : ℝ) :
    MeasurableSet
      {z : ℝ × (ℝ≥0 → ℝ) |
        ∀ j : ℕ, τ j ≤ T →
          0 ≤ z.1 + z.2 (τ j) ∧ z.1 + z.2 (τ j) ≤ a} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
