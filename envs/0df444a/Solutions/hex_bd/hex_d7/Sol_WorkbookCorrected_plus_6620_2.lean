-- Prove2me | solution 2 for WorkbookCorrected.plus_6620
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:43:04.883142+00:00
-- url     : https://prove2.me/submissions/e1828191-b854-4395-96b7-cb9bee9a17e1

import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
theorem solution : (0:ℚ) + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 + 0 = (0:ℚ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
