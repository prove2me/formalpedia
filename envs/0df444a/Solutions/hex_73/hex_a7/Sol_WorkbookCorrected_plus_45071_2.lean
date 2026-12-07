-- Prove2me | solution 2 for WorkbookCorrected.plus_45071
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:52.753487+00:00
-- url     : https://prove2.me/submissions/0f91dcdd-5374-41ff-8604-55fd51c55333

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 3) * (Nat.choose 4 2) * (Nat.choose 6 2) = 540 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
