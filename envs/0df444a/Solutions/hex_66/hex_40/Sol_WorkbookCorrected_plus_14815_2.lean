-- Prove2me | solution 2 for WorkbookCorrected.plus_14815
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:05.474038+00:00
-- url     : https://prove2.me/submissions/b7a93f6d-31be-4d8c-98fe-f53894517e85

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.factorial 6))/((Nat.factorial 2)*(Nat.factorial 3)) = 60 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
