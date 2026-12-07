-- Prove2me | solution 2 for WorkbookCorrected.plus_80286
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:18:12.158967+00:00
-- url     : https://prove2.me/submissions/0aa3884c-4bbd-4581-a97d-4d73f52b3871

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (1 : ℕ) * 3 ^ 7 - 3 * 2 ^ 7 + 3 * 1 ^ 7 = 1806 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
