-- Prove2me | solution 2 for WorkbookCorrected.plus_53376
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:19:14.759931+00:00
-- url     : https://prove2.me/submissions/e925f0b6-15d8-48af-9566-5cc086e1ea71

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (14 : ℕ) * Nat.factorial 3 * Nat.factorial 3 + 4 * Nat.factorial 3 * Nat.factorial 3 = 18 * Nat.factorial 3 * Nat.factorial 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
