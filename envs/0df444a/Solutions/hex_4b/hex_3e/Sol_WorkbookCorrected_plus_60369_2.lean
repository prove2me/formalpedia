-- Prove2me | solution 2 for WorkbookCorrected.plus_60369
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:20.531482+00:00
-- url     : https://prove2.me/submissions/f8afb238-05c7-4075-a2d5-cc3c0f9651a9

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (1792 : ℕ) - 400 - 432 - 464 = 496 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
