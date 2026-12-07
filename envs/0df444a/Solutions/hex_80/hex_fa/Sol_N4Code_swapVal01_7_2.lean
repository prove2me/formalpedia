-- Prove2me | solution 2 for N4Code.swapVal01_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:55.243526+00:00
-- url     : https://prove2.me/submissions/f22c52db-9b79-44c9-ac44-12c5992b3397

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : swapVal01 7 = 4 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
