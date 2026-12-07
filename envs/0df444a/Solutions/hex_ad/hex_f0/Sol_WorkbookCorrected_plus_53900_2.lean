-- Prove2me | solution 2 for WorkbookCorrected.plus_53900
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:58.16073+00:00
-- url     : https://prove2.me/submissions/d18a0868-d26e-4ffa-9629-9d23b733b41d

import Mathlib.Tactic.NormNum
theorem solution : 122 + 145 + 170 + 197 + 226 + 257 + 290 + 325 + 362 + 401 = 2495 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
