-- Prove2me | solution 1 for RealIntervals.interior_BoundedInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:32:08.941843+00:00
-- url     : https://prove2.me/submissions/57af9641-7a4d-4549-85ae-ba791451cbe5

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : interior (BoundedInterval_as_set I) = Ioo I.left_endpoint I.right_endpoint := by
  rw [BoundedInterval_as_set.eq_def]
  have ⟨a, b, lt, kind⟩ := I
  match kind with
  | IooKind => dsimp; exact interior_Ioo
  | IocKind => dsimp; exact interior_Ioc
  | IcoKind => dsimp; exact interior_Ico
  | IccKind => dsimp; exact interior_Icc
end RealIntervals
