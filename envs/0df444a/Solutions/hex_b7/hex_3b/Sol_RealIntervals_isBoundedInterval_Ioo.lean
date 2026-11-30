-- Prove2me | solution 1 for RealIntervals.isBoundedInterval_Ioo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:41:13.829389+00:00
-- url     : https://prove2.me/submissions/0fa448f3-6d89-4ba3-8b8a-b34334eee9c4

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (a b : ℝ) (lt : a < b) : isBoundedInterval (Ioo a b) := by
  use ⟨a, b, lt, IooKind⟩; simp only [BoundedInterval_as_set]
end RealIntervals
