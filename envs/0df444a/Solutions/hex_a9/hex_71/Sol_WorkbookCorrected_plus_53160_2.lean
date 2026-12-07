-- Prove2me | solution 2 for WorkbookCorrected.plus_53160
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:17.677573+00:00
-- url     : https://prove2.me/submissions/8694589a-54c2-4bce-a9b8-247710cfc2e4

import Mathlib.Tactic.NormNum
theorem solution : 1 + 20 + 180 + 960 + 3360 + 8064 + 13440 + 15360 + 11520 + 5120 + 1024 = 59049 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
