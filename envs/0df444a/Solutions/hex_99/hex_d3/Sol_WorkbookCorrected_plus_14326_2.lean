-- Prove2me | solution 2 for WorkbookCorrected.plus_14326
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.103728+00:00
-- url     : https://prove2.me/submissions/272d118a-1998-4614-92c7-257ce2114e3b

import Mathlib.Tactic.NormNum
theorem solution : 3 ^ 7 = 2187 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
