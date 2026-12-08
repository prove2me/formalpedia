-- Prove2me | solution 3 for OAI.PiExponent.DeterminantContradiction.simplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.262195+00:00
-- url     : https://prove2.me/submissions/538faa3f-00d5-41bf-b049-d2e5330c56a3

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open scoped BigOperators
theorem solution (m : Nat) (T : Real) :
    MeasurableSet {x : Fin m → Real | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) < T} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
