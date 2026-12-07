-- Prove2me | solution 3 for WorkbookCorrected.plus_50061
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.613829+00:00
-- url     : https://prove2.me/submissions/92a722d5-616b-485f-aace-c636b45ddc04

import Mathlib.Tactic.NormNum
theorem solution : 210 - 80 = 130 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
