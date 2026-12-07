-- Prove2me | solution 2 for WorkbookCorrected.plus_79038
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:26:15.720626+00:00
-- url     : https://prove2.me/submissions/c1fb1c41-2d95-474f-9793-7d0fe7244d5e

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 6 / (Nat.factorial 2 * Nat.factorial 2) = 180 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
