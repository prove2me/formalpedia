-- Prove2me | solution 2 for N4Code.swap01_apply0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:10.660986+00:00
-- url     : https://prove2.me/submissions/be7ab403-9443-428a-9d9b-fe95bceacf66

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : swap01 0 = (1 : Fin 4) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
