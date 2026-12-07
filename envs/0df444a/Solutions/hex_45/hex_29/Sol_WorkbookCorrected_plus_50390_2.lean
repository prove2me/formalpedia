-- Prove2me | solution 2 for WorkbookCorrected.plus_50390
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:02.074356+00:00
-- url     : https://prove2.me/submissions/2c14bd7d-5372-45dd-a7b4-6424d86c4e10

import Mathlib.Tactic.NormNum
theorem solution : 169 + 144 + 121 + 100 + 81 + 64 + 49 + 36 + 25 + 16 + 9 + 4 + 1 = 819 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
