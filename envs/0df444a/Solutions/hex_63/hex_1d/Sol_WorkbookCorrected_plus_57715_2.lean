-- Prove2me | solution 2 for WorkbookCorrected.plus_57715
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:22.96636+00:00
-- url     : https://prove2.me/submissions/a784b5c9-1453-402d-8aec-8b81a8448d48

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
theorem solution : Real.pi - Real.pi = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
