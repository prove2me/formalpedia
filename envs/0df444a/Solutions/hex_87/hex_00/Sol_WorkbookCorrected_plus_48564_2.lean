-- Prove2me | solution 2 for WorkbookCorrected.plus_48564
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:15.950297+00:00
-- url     : https://prove2.me/submissions/35214f97-4b7b-4bb3-83d8-7ca52e4602f4

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 10 / (Nat.factorial 2 * Nat.factorial 8) = 45 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
