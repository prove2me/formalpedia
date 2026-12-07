-- Prove2me | solution 2 for WorkbookCorrected.plus_54975
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:25:45.210692+00:00
-- url     : https://prove2.me/submissions/01134a81-747d-4a0f-bb6a-822ddda5518f

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (1000 : ℕ) + (1000 - 9) + (1000 - 99) + (1000 - 999) = 2893 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
