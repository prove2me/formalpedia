-- Prove2me | solution 2 for WorkbookCorrected.plus_51689
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:43.227131+00:00
-- url     : https://prove2.me/submissions/3d111a3a-a064-439c-8369-4db8983ceb4b

import Mathlib.Tactic.NormNum
theorem solution : 6 + 12 + 20 + 30 + 42 + 56 + 72 + 90 + 110 + 132 = 570 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
