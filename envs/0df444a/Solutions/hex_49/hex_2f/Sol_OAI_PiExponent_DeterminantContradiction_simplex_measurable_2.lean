-- Prove2me | solution 2 for OAI.PiExponent.DeterminantContradiction.simplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:23:38.35254+00:00
-- url     : https://prove2.me/submissions/00876f52-8c5b-4ebf-81f9-a0beb4436228

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open scoped BigOperators
theorem solution (m : Nat) (T : Real) :
    MeasurableSet {x : Fin m → Real | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) < T} := by 
  first | continuity | measurability | simp
