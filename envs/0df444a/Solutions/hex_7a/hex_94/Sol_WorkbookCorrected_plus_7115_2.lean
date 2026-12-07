-- Prove2me | solution 2 for WorkbookCorrected.plus_7115
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.753606+00:00
-- url     : https://prove2.me/submissions/5418ba46-9c4e-4ad7-91f8-73e42951b807

import Mathlib.Tactic.NormNum
theorem solution : 25497420 = 25497420 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
