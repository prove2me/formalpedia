-- Prove2me | solution 2 for WorkbookCorrected.plus_17744
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:12.809939+00:00
-- url     : https://prove2.me/submissions/a28634bf-5752-4c05-b0cf-aa096908e305

import Mathlib.Tactic.NormNum
theorem solution : 1*1 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
