-- Prove2me | solution 2 for WorkbookCorrected.plus_21622
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:46.188073+00:00
-- url     : https://prove2.me/submissions/b94084e3-ce9f-48a9-8975-948ed95c6601

import Mathlib.Tactic.NormNum
theorem solution : (10 = 5 + 5) ∧ (11 = 5 + 6) ∧ (12 = 6 + 6) ∧ (13 = 5 + 6 + 2) ∧ (14 = 5 + 5 + 2 + 2) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
