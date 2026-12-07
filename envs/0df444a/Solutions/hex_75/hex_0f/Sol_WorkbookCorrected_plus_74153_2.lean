-- Prove2me | solution 2 for WorkbookCorrected.plus_74153
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:13.547556+00:00
-- url     : https://prove2.me/submissions/ad0d6bf4-8bd1-4b4e-88f3-4eaadaa19fb1

import Mathlib.Tactic.NormNum
theorem solution : 5050 = 5050 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
