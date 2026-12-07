-- Prove2me | solution 2 for WorkbookCorrected.plus_357
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:16:56.361074+00:00
-- url     : https://prove2.me/submissions/a6b68881-96de-4355-a7f0-b29e8a9d5888

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 14 5) - (Nat.choose 10 5) = 1750 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
