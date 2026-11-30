-- Prove2me | solution 1 for Kyprianou.Ch05.crossingJumpTimeUniqueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:01:48.857374+00:00
-- url     : https://prove2.me/submissions/22ac07e0-1b92-483a-be9d-57f18ee8fa5c

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false

/-- Unique strict crossing jump on an ordered path. -/
theorem solution
    (Y Yleft : NNReal → Real)
    (hLeftBound : ∀ s t : NNReal, s < t → Y s ≤ Yleft t)
    (x : Real) (s t : NNReal)
    (hs : Yleft s ≤ x ∧ x < Y s)
    (ht : Yleft t ≤ x ∧ x < Y t) :
    s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim ((not_lt_of_ge (le_trans (hLeftBound s t h) ht.1)) hs.2)
  · exact h
  · exact False.elim ((not_lt_of_ge (le_trans (hLeftBound t s h) hs.1)) ht.2)
