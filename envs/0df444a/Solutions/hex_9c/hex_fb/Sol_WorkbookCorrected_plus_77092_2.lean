-- Prove2me | solution 2 for WorkbookCorrected.plus_77092
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:24.193833+00:00
-- url     : https://prove2.me/submissions/2e061274-eb1f-476e-87b9-0762969087f7

import Mathlib.Tactic.NormNum
theorem solution : 1 + 3 + 6 + 10 + 15 + 21 + 28 + 36 + 45 + 55 + 66 + 78 + 91 + 105 + 120 + 136 = 816 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
