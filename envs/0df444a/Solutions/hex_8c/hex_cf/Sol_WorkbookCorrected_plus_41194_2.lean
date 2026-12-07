-- Prove2me | solution 2 for WorkbookCorrected.plus_41194
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:45.931742+00:00
-- url     : https://prove2.me/submissions/ed4d4296-0595-4bfd-9f6e-370fdf320ec9

import Mathlib.Tactic.NormNum
theorem solution : 1 + 5 + 10 + 10 + 5 + 1 = 32 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
