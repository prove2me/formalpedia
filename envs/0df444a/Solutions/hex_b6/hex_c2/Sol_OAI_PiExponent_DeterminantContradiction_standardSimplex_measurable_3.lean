-- Prove2me | solution 3 for OAI.PiExponent.DeterminantContradiction.standardSimplex_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.004406+00:00
-- url     : https://prove2.me/submissions/e93f2ca9-bfd2-4bb9-90d9-cf96b656db64

import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open scoped BigOperators
theorem solution (n : Nat) :
    MeasurableSet {y : Fin n → Real | (∀ i, 0 ≤ y i) ∧ (∑ i, y i) ≤ 1} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
