-- Prove2me | solution 2 for OAI.PiExponent.DeterminantContradiction.standardSimplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:50:08.167818+00:00
-- url     : https://prove2.me/submissions/7ee2fd8d-d095-4575-b1ce-aff40b27da55

import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open scoped BigOperators
theorem solution (n : Nat) :
    MeasurableSet {y : Fin n → Real | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1} := by 
  first | continuity | measurability | simp
