-- Prove2me | solution 2 for WorkbookCorrected.plus_38483
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:53:50.528161+00:00
-- url     : https://prove2.me/submissions/635e44e7-2d38-4243-82ba-5ee76c7a909a

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
theorem solution : (10:ℚ) * ((Nat.choose 1 1) * (Nat.choose 9 4)) = (1:ℚ) * ((Nat.choose 10 1) * (Nat.choose 9 4)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
