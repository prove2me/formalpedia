-- Prove2me | solution 2 for WorkbookCorrected.plus_75905
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:12.480747+00:00
-- url     : https://prove2.me/submissions/5a5a78c4-4225-41e6-8743-16d376cd3514

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 10 5) = 252 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
