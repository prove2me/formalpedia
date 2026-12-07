-- Prove2me | solution 1 for WorkbookCorrected.plus_probe_sep23
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:14.718254+00:00
-- url     : https://prove2.me/submissions/ba5e675f-d1e8-49ea-be3b-a3dcbe3d1f68

import Mathlib.Tactic.NormNum
theorem solution : (2:Nat) + 2 = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
