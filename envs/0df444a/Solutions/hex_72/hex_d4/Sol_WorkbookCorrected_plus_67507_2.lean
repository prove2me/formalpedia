-- Prove2me | solution 2 for WorkbookCorrected.plus_67507
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:54:12.193409+00:00
-- url     : https://prove2.me/submissions/95746cb5-77ce-4ef8-b9e8-4069545a2bde

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (13 : ℕ) * 12 + (13 * 12) / 2 = 234 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
