-- Prove2me | solution 2 for WorkbookCorrected.plus_21745
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.645178+00:00
-- url     : https://prove2.me/submissions/c38f2a19-3121-4522-8f98-adbe134f3034

import Mathlib.Tactic.NormNum
theorem solution : 84 = 3 * 4 * 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
