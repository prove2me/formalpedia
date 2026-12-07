-- Prove2me | solution 2 for WorkbookCorrected.plus_6101
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:34.697213+00:00
-- url     : https://prove2.me/submissions/f301dfaf-3918-4a1a-85be-a1ef7bae2315

import Mathlib.Tactic.NormNum
theorem solution : ((Nat.factorial 7))/((Nat.factorial 3)*(Nat.factorial 2)*(Nat.factorial 2)) = 210 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
