-- Prove2me | solution 2 for WorkbookCorrected.plus_26499
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:19.217507+00:00
-- url     : https://prove2.me/submissions/afe3c94b-6a61-4774-89e3-b29e0a07c7a3

import Mathlib.Data.Nat.Totient
theorem solution : Nat.totient 2 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
