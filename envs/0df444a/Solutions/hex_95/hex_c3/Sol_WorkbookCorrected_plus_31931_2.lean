-- Prove2me | solution 2 for WorkbookCorrected.plus_31931
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:13:47.529572+00:00
-- url     : https://prove2.me/submissions/aac33fdf-644f-400d-8871-670b5076fee8

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : 10 * 8 * 6 * 4 / (Nat.factorial 4) = 80 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
