-- Prove2me | solution 2 for WorkbookCorrected.plus_1673
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.786976+00:00
-- url     : https://prove2.me/submissions/f8565a36-e7c2-45fa-b96b-849f5c16f1e1

import Mathlib.Tactic.NormNum
theorem solution : 2 + 4 + 8 + 16 = 30 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
