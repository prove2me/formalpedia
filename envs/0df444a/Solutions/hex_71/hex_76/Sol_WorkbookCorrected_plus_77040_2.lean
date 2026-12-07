-- Prove2me | solution 2 for WorkbookCorrected.plus_77040
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:22.476031+00:00
-- url     : https://prove2.me/submissions/8b1c8d62-a9c9-4335-b2a0-efc0a81dbccf

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (750 : ℕ) - 536 = 214 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
