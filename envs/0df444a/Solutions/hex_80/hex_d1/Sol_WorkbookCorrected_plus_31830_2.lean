-- Prove2me | solution 2 for WorkbookCorrected.plus_31830
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:58.824479+00:00
-- url     : https://prove2.me/submissions/91526953-a4fd-4206-b77a-8cb97e005e19

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose (6 + 4 - 1) 4) = 126 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
