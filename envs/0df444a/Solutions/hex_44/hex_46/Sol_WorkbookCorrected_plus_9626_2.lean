-- Prove2me | solution 2 for WorkbookCorrected.plus_9626
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:55:29.516007+00:00
-- url     : https://prove2.me/submissions/7748ec72-4a4c-4259-83ab-b80779c46508

import Mathlib.Tactic.NormNum
theorem solution : 9 + 36 + 84 + 126 + 126 + 84 + 36 + 9 + 1 = 511 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
