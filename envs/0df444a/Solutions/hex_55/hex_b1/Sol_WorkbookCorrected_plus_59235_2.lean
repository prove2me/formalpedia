-- Prove2me | solution 2 for WorkbookCorrected.plus_59235
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.385479+00:00
-- url     : https://prove2.me/submissions/408caa90-a0eb-4952-9b56-3b315a39142a

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 49 2) = 1176 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
