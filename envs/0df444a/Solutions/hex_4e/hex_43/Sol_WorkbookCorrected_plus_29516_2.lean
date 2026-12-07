-- Prove2me | solution 2 for WorkbookCorrected.plus_29516
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:31.282733+00:00
-- url     : https://prove2.me/submissions/99d67a64-7591-4b46-a6ff-04a11e0e0d58

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.choose 2 2) = 1) ∧ ((Nat.choose 3 3) = 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
