-- Prove2me | solution 2 for WorkbookCorrected.plus_1247
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:27.101503+00:00
-- url     : https://prove2.me/submissions/a1295eaf-4eb2-4ec9-946f-83e3bc40f054

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
theorem solution : (7:ℝ) = (10:ℝ) ^ Real.logb 10 7 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
