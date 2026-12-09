-- Prove2me | solution 1 for GlobalTheory.MBLow.TanExp.isLocalRing_dualNumber
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:16.377159+00:00
-- url     : https://prove2.me/submissions/cfe9f6d3-079d-41b0-af61-80f53d376ae1

import Mathlib
set_option autoImplicit false

theorem solution (V : Type) [CommRing V] [IsLocalRing V] : IsLocalRing (DualNumber V) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self ?_
  intro x
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self x.fst
