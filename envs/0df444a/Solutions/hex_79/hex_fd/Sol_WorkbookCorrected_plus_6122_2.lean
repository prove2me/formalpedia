-- Prove2me | solution 2 for WorkbookCorrected.plus_6122
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:28.427487+00:00
-- url     : https://prove2.me/submissions/e959b117-668c-48ea-886a-b438874a8479

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 16 4 - Nat.choose 14 4 = 819 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
