-- Prove2me | solution 2 for WorkbookCorrected.plus_40193
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:47.535273+00:00
-- url     : https://prove2.me/submissions/1bf52b58-6fc5-4d8b-b049-a52adab2c09b

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 3 2 * Nat.factorial 4) = 72 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
