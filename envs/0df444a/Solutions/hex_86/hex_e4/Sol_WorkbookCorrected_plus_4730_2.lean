-- Prove2me | solution 2 for WorkbookCorrected.plus_4730
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:51.33338+00:00
-- url     : https://prove2.me/submissions/520ca336-3820-4d02-818d-cd0f938be829

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : 2005 * 2004 * 2003 / (Nat.factorial 3) = 2 * 5 * 167 * 401 * 2003 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
