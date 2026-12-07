-- Prove2me | solution 2 for WorkbookCorrected.plus_45366
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:07.248847+00:00
-- url     : https://prove2.me/submissions/dbce5362-0ee6-4af8-ac40-de1f943fb36c

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : Nat.choose 9 4 = 126 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
