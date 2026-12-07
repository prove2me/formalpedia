-- Prove2me | solution 2 for WorkbookCorrected.plus_45239
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:43.620288+00:00
-- url     : https://prove2.me/submissions/4cc09515-0e26-44c4-b282-80bc1a768217

import Mathlib.Tactic.NormNum
theorem solution : 1 + 11 + 55 + 165 + 330 + 462 + 462 + 330 + 165 + 55 + 11 + 1 = 2048 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
