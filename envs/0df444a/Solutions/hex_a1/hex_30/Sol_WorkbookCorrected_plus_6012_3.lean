-- Prove2me | solution 3 for WorkbookCorrected.plus_6012
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:27.211662+00:00
-- url     : https://prove2.me/submissions/3683ee2a-6935-4280-a9b9-30863a976697

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
theorem solution : (5/8:ℚ) = (5/8:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
