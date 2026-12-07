-- Prove2me | solution 2 for WorkbookCorrected.plus_69069
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:52:21.875699+00:00
-- url     : https://prove2.me/submissions/070a3760-bbaa-4c3b-9693-a8a7c2ad2c41

import Mathlib.Data.Nat.Choose.Basic
theorem solution : 4 ^ 6 - (Nat.choose 4 3 * 3 ^ 6) + (Nat.choose 4 2 * 2 ^ 6) - (Nat.choose 4 1 * 1 ^ 6) = 1560 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
