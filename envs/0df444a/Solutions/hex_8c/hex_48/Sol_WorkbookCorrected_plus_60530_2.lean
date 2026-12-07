-- Prove2me | solution 2 for WorkbookCorrected.plus_60530
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:22.069346+00:00
-- url     : https://prove2.me/submissions/30cb7dfd-3635-4d7f-8aba-d67ce1474cce

import Mathlib.Tactic.NormNum
theorem solution : 5 ^ 2 * 4 ^ 3 = 1600 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
