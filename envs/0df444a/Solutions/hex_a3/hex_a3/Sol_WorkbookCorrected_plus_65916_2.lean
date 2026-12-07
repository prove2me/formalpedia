-- Prove2me | solution 2 for WorkbookCorrected.plus_65916
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:06:39.477484+00:00
-- url     : https://prove2.me/submissions/34dad45f-23d0-4a08-9d82-07a060f5b624

import Mathlib.Tactic.NormNum
theorem solution : 1 + 3 + 6 + 10 + 15 + 21 + 28 + 36 + 45 + 55 + 66 + 78 + 91 + 105 + 120 + 136 + 153 + 171 = 1140 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
