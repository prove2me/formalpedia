-- Prove2me | solution 2 for WorkbookCorrected.plus_57098
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:04.092423+00:00
-- url     : https://prove2.me/submissions/7d0a19b7-41e9-4aec-8ba4-b40b9a52d5f7

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 6 2 = 15 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
