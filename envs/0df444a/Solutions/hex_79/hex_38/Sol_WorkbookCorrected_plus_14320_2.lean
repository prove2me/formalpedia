-- Prove2me | solution 2 for WorkbookCorrected.plus_14320
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:22.536559+00:00
-- url     : https://prove2.me/submissions/a102bab7-3457-47b5-b74d-6c7331006eae

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
theorem solution : Real.tan (Real.pi / 4) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
