-- Prove2me | solution 2 for N4Code.swap23_0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:11.577492+00:00
-- url     : https://prove2.me/submissions/8c6625e1-4575-48c4-8d1c-3e604f851fe2

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
theorem solution : swap23 0 = (0 : Fin 4) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
