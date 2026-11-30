-- Prove2me | solution 1 for N4Code.colVal_col5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:01.341386+00:00
-- url     : https://prove2.me/submissions/505c007c-21da-4a8f-b050-b70809e79b7b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : colVal col5 = 5 := by decide
end N4Code
