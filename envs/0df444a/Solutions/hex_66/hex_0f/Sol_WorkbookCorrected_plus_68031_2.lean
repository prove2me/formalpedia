-- Prove2me | solution 2 for WorkbookCorrected.plus_68031
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.640744+00:00
-- url     : https://prove2.me/submissions/ef6f9ff2-0a0c-42f1-85fc-5e7379300e57

import Mathlib.Tactic.NormNum
theorem solution : 16 ^ 4 = 65536 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
