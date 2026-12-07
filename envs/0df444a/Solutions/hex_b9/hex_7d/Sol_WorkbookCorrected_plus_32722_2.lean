-- Prove2me | solution 2 for WorkbookCorrected.plus_32722
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.416028+00:00
-- url     : https://prove2.me/submissions/fb8fef57-d61b-4c74-bbdf-4056efafb8e6

import Mathlib.Tactic.NormNum
theorem solution : 171700 = 171700 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
