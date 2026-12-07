-- Prove2me | solution 2 for WorkbookCorrected.plus_51899
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.52914+00:00
-- url     : https://prove2.me/submissions/51ea49d4-194e-4eb8-8383-fee7617dd8dd

import Mathlib.Tactic.NormNum
theorem solution : 60 + 90 = 150 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
