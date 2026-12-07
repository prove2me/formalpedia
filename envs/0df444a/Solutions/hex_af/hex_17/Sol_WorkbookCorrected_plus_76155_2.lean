-- Prove2me | solution 2 for WorkbookCorrected.plus_76155
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.207318+00:00
-- url     : https://prove2.me/submissions/22b2ccb0-dd9e-4118-89b4-7f8422844369

import Mathlib.Tactic.NormNum
theorem solution : 2 ^ 6 = 64 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
