-- Prove2me | solution 2 for WorkbookCorrected.plus_46775
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:30.122736+00:00
-- url     : https://prove2.me/submissions/a08fe348-22fa-492d-ad07-4c3853a5c919

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : 3 * ((Nat.factorial 4) / ((Nat.factorial 2) * (Nat.factorial 1) * (Nat.factorial 1))) = 36 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
