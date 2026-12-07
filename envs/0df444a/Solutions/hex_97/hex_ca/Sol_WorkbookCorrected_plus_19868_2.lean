-- Prove2me | solution 2 for WorkbookCorrected.plus_19868
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.443245+00:00
-- url     : https://prove2.me/submissions/3b957a17-3461-4305-8505-879b7e9ebbfa

import Mathlib.Tactic.NormNum
theorem solution : 5*6*7 = 2*3*5*7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
