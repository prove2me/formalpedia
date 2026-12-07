-- Prove2me | solution 2 for WorkbookCorrected.plus_74258
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:24.723908+00:00
-- url     : https://prove2.me/submissions/96e3ffbc-83c2-454a-a6f8-39adffd4f391

import Mathlib.Data.Nat.Choose.Basic
theorem solution : Nat.choose 105 2 = 5460 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
