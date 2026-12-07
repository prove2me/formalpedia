-- Prove2me | solution 2 for WorkbookCorrected.plus_68935
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.343075+00:00
-- url     : https://prove2.me/submissions/cd4c2070-2eba-45f0-bcb0-8d188548c7dc

import Mathlib.Tactic.NormNum
theorem solution : 333300 = 333300 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
