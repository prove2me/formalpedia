-- Prove2me | solution 2 for WorkbookCorrected.plus_59237
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:03.68657+00:00
-- url     : https://prove2.me/submissions/71874265-3d31-4da5-9ea3-06dd9e6d57b5

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 8 2 = 28 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
