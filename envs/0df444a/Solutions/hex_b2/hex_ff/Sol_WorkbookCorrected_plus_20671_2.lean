-- Prove2me | solution 2 for WorkbookCorrected.plus_20671
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.784648+00:00
-- url     : https://prove2.me/submissions/d56db985-4fb5-4222-b633-3bc40d248cce

import Mathlib.Tactic.NormNum
theorem solution : 256^3 = 256*256*256 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
