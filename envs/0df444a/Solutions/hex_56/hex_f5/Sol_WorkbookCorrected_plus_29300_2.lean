-- Prove2me | solution 2 for WorkbookCorrected.plus_29300
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.454458+00:00
-- url     : https://prove2.me/submissions/bb179b03-2fbf-449f-8285-aa72505d6263

import Mathlib.Tactic.NormNum
theorem solution : 290035 = 290035 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
