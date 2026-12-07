-- Prove2me | solution 2 for WorkbookCorrected.plus_76697
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:38.338075+00:00
-- url     : https://prove2.me/submissions/fbec5f77-e145-4c85-8c9b-319aa7b254c3

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
theorem solution : (1/100:ℚ) = (1/100:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
