-- Prove2me | solution 2 for WorkbookCorrected.plus_66909
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:17.485039+00:00
-- url     : https://prove2.me/submissions/4d17b637-09bf-4c4e-9b28-bb6b2236e0e9

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 25 3) = 2300 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
