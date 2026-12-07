-- Prove2me | solution 2 for WorkbookCorrected.plus_29508
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:09.631569+00:00
-- url     : https://prove2.me/submissions/2560d5f7-d1f5-40f0-9008-37b2da017391

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 6 3) = 20 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
