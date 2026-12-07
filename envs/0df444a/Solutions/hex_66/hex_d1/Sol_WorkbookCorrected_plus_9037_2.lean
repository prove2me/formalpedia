-- Prove2me | solution 2 for WorkbookCorrected.plus_9037
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:39:57.652367+00:00
-- url     : https://prove2.me/submissions/4eee855d-5e00-461f-940c-a2d07d77f955

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 10) / ((Nat.factorial 8) * (Nat.factorial 2)) * ((Nat.factorial 4) / ((Nat.factorial 2) * (Nat.factorial 2))) * ((Nat.factorial 4) / ((Nat.factorial 2) * (Nat.factorial 2))) = 1620 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
