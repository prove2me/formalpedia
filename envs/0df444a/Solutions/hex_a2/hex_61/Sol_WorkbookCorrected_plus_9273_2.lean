-- Prove2me | solution 2 for WorkbookCorrected.plus_9273
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:32:37.374381+00:00
-- url     : https://prove2.me/submissions/d7a888ef-fee7-4151-95d1-2215ccdc8cc7

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : ((Nat.choose 8 4) * (Nat.factorial 7) * (Nat.factorial 4)) = 8467200 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
