-- Prove2me | solution 2 for WorkbookCorrected.plus_51564
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:44.044518+00:00
-- url     : https://prove2.me/submissions/d68d2378-49e2-4b9b-acff-a55c04018128

import Mathlib.Data.Nat.Choose.Basic
theorem solution (n : ℕ) : Nat.choose n 0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
