-- Prove2me | solution 2 for WorkbookCorrected.plus_25691
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.271285+00:00
-- url     : https://prove2.me/submissions/512480bf-1ebe-48fe-91c8-7a21c812945a

import Mathlib.Tactic.NormNum
theorem solution : 5 + 10 + 1 = 16 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
