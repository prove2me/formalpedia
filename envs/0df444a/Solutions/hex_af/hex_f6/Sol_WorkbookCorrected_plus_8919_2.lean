-- Prove2me | solution 2 for WorkbookCorrected.plus_8919
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.758618+00:00
-- url     : https://prove2.me/submissions/2f5fffa2-ddc9-4699-8209-14d86da083bf

import Mathlib.Tactic.NormNum
theorem solution : 1 + 4 + 9 + 16 = 30 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
