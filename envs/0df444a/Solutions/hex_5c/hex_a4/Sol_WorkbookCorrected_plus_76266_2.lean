-- Prove2me | solution 2 for WorkbookCorrected.plus_76266
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:10.236583+00:00
-- url     : https://prove2.me/submissions/9f9434d1-777b-4eef-a982-93ced404cdb7

import Mathlib.Data.Nat.Choose.Basic
theorem solution : Nat.choose 4 2 - 2 = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
