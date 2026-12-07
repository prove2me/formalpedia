-- Prove2me | solution 2 for N4Code.colVal_col5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:55.910855+00:00
-- url     : https://prove2.me/submissions/7abc5651-4718-4925-aad4-17b867fb46be

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
theorem solution : colVal col5 = 5 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
