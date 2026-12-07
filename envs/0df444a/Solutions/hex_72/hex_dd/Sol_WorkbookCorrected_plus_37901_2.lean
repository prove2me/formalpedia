-- Prove2me | solution 2 for WorkbookCorrected.plus_37901
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:17:38.593488+00:00
-- url     : https://prove2.me/submissions/4709cdf7-f981-4bfc-938a-8347e97ca6bd

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.factorial 10)/((Nat.factorial 2)*(Nat.factorial 3)))-((Nat.factorial 9)/((Nat.factorial 2)*(Nat.factorial 2))) = 211680 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
