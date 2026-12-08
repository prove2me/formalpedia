-- Prove2me | solution 4 for OAI.PiExponent.DeterminantContradiction.simplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:36:31.391704+00:00
-- url     : https://prove2.me/submissions/835a937f-de05-43a2-a6c6-9ac21c85f93d

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open scoped BigOperators
theorem solution (m : Nat) (T : Real) :
    MeasurableSet {x : Fin m → Real | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) < T} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
