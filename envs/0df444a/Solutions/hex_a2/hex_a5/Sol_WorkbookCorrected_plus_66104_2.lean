-- Prove2me | solution 2 for WorkbookCorrected.plus_66104
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:22.456881+00:00
-- url     : https://prove2.me/submissions/091138c9-aebf-417d-ab44-498724fb6a3d

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
theorem solution : Real.cos (Real.pi / 2) = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
