-- Prove2me | solution 3 for WorkbookCorrected.plus_48475
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.66882+00:00
-- url     : https://prove2.me/submissions/c564b13e-ed5b-4ae8-abbd-3c8afa202c41

import Mathlib.Tactic.NormNum
theorem solution : 56 + 65 + 33 = 154 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
