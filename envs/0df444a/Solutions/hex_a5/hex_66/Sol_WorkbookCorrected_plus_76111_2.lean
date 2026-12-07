-- Prove2me | solution 2 for WorkbookCorrected.plus_76111
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:51.16618+00:00
-- url     : https://prove2.me/submissions/8e9fc973-8038-4f6f-acd5-e0abf0182bc0

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (29 : ℕ) * 39 * 38 * 37 + 3 * 40 * 39 * 38 = 1768026 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
