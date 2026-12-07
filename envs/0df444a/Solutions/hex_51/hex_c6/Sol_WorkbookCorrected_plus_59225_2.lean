-- Prove2me | solution 2 for WorkbookCorrected.plus_59225
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:42.553112+00:00
-- url     : https://prove2.me/submissions/22c8a149-e3cb-4d1f-bd2d-076b87198efa

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.choose 9 3) * (Nat.choose 6 3) * (Nat.choose 3 3)) = 1680 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
