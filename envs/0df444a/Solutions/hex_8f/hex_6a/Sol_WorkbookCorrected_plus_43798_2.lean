-- Prove2me | solution 2 for WorkbookCorrected.plus_43798
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:24.364623+00:00
-- url     : https://prove2.me/submissions/a8116e1d-399b-48c6-a678-965e52eeed91

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 52 4) = 270725 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
