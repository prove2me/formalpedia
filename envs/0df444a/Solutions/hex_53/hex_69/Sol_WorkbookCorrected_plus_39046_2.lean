-- Prove2me | solution 2 for WorkbookCorrected.plus_39046
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:40:15.126819+00:00
-- url     : https://prove2.me/submissions/bc458076-ca98-42d2-9829-4ff77b14279a

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.factorial 9 / (Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 4) = 3780 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
