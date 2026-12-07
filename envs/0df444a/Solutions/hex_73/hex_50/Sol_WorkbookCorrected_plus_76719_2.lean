-- Prove2me | solution 2 for WorkbookCorrected.plus_76719
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:14:07.494739+00:00
-- url     : https://prove2.me/submissions/381ae822-c86d-4c6d-b2ac-1e6041c2a4cf

import Mathlib.Data.Nat.Choose.Basic
theorem solution : Nat.choose 18 4 - Nat.choose 10 3 = 2940 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
