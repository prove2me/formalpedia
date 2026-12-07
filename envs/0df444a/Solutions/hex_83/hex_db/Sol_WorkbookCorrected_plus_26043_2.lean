-- Prove2me | solution 2 for WorkbookCorrected.plus_26043
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:10:13.086025+00:00
-- url     : https://prove2.me/submissions/fa22f5e9-c15e-4413-86ea-f8cc25ef2fe4

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose (15-1) (3-1)) = 91 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
