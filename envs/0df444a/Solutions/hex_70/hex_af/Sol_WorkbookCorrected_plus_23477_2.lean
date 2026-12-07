-- Prove2me | solution 2 for WorkbookCorrected.plus_23477
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:11:13.816885+00:00
-- url     : https://prove2.me/submissions/17dbb61e-ca15-4a0b-9465-2c3e0e6c7a69

import Mathlib.Tactic.NormNum
theorem solution : 169 + 196 + 225 + 256 + 289 + 324 + 361 + 400 + 441 + 484 + 529 + 576 + 625 + 676 + 729 + 784 + 841 + 900 = 8805 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
