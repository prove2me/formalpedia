-- Prove2me | solution 2 for WorkbookCorrected.plus_26684
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:53:25.228316+00:00
-- url     : https://prove2.me/submissions/94281834-550f-41ee-87f8-81b59430606c

import Mathlib.Tactic.NormNum
theorem solution : 1355454220 = 1355454220 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
