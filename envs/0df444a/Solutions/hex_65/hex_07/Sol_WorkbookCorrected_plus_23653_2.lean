-- Prove2me | solution 2 for WorkbookCorrected.plus_23653
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:29.242721+00:00
-- url     : https://prove2.me/submissions/db10dfc1-2d43-4e08-b42d-5158d41b7b1c

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (5 : ℕ) ^ 5 = 3125 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
