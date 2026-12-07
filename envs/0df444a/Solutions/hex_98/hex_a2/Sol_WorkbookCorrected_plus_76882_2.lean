-- Prove2me | solution 2 for WorkbookCorrected.plus_76882
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:20.970614+00:00
-- url     : https://prove2.me/submissions/277918c4-166c-4538-b481-51b99dc6b4c3

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (3 : ℕ) * 3 * 1 = 9 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
