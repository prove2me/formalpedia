-- Prove2me | solution 2 for WorkbookCorrected.plus_54661
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:04.641101+00:00
-- url     : https://prove2.me/submissions/ae73b03a-9092-4893-9870-7134e115ce16

import Mathlib.Tactic.NormNum
theorem solution : (123 + 4 + 5 + 6 + 7 + 8 - 9 = 144) ∧ (123 - 4 - 5 + 6 + 7 + 8 + 9 = 144) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
