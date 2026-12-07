-- Prove2me | solution 2 for WorkbookCorrected.plus_8153
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:15.879319+00:00
-- url     : https://prove2.me/submissions/48c00895-727f-4a7b-a75d-877df68fa95a

import Mathlib.Tactic.NormNum
theorem solution : 10 * 5 * 5 = 250 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
