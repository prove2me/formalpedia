-- Prove2me | solution 2 for WorkbookCorrected.plus_65348
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:31.585636+00:00
-- url     : https://prove2.me/submissions/93840e8d-0a35-4d04-819e-14135f124b92

import Mathlib.Data.Nat.Factorial.Basic
theorem solution : Nat.factorial 3 * 2 * 3 = 36 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
