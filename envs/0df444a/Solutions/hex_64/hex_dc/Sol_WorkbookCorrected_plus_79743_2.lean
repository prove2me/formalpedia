-- Prove2me | solution 2 for WorkbookCorrected.plus_79743
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:48.280473+00:00
-- url     : https://prove2.me/submissions/ec385f07-f2f6-4fcf-bfa2-9273c976bfc1

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (6 : ℕ) ^ 10 = 2 ^ 10 * 3 ^ 10 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
