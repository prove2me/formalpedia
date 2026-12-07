-- Prove2me | solution 2 for WorkbookCorrected.plus_44263
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:19:33.823884+00:00
-- url     : https://prove2.me/submissions/4869e8bf-1240-45ae-a090-36a980beaf15

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 6 5 + (Nat.choose 5 5) + 11 * (Nat.choose 6 4 + (Nat.choose 5 4)) + 30 * (Nat.choose 6 3 + (Nat.choose 5 3))) = 1127 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
