-- Prove2me | solution 2 for WorkbookCorrected.plus_45694
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:43:53.306388+00:00
-- url     : https://prove2.me/submissions/3d20f00d-dd70-48c4-9d1d-44e0c7efd4bf

import Mathlib.Tactic.NormNum
theorem solution : 1*500+2*334+3*125+4*33+5*7+6*1=1716 := by 
  first | rfl | trivial | tauto
