-- Prove2me | solution 2 for WorkbookCorrected.plus_31871
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:46.97556+00:00
-- url     : https://prove2.me/submissions/f51fa499-baaf-4587-869f-e56788a11397

import Mathlib.Tactic.NormNum
theorem solution : 3 + 4 + 6 + 12 + 12 + 18 = 55 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
