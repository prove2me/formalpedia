-- Prove2me | solution 1 for N4Code.colVal_col6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:06.086665+00:00
-- url     : https://prove2.me/submissions/92b8638a-fc4c-4165-b30c-accca64d611b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution : colVal col6 = 6 := by decide
end N4Code
