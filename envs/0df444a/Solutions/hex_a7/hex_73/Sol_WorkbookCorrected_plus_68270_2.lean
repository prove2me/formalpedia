-- Prove2me | solution 2 for WorkbookCorrected.plus_68270
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.475693+00:00
-- url     : https://prove2.me/submissions/25c8eb9d-a604-4acc-a71b-d6d1c1b69d09

import Mathlib.Tactic.NormNum
theorem solution : 1 + 2 + 3 + 4 = 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
