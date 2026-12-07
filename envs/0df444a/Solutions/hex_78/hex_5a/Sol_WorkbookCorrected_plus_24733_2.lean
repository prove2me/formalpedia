-- Prove2me | solution 2 for WorkbookCorrected.plus_24733
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:15.223554+00:00
-- url     : https://prove2.me/submissions/efedbdd7-2b92-40aa-ad38-e754df7c5ddb

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 11 6) - 1 - 30 - 6 = 425 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
