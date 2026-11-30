-- Prove2me | solution 1 for N4Code.rowPermute_swap23_col5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:44:37.967209+00:00
-- url     : https://prove2.me/submissions/67a5d54c-c1be-4195-b2f4-1baed09ade58

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution :
    rowPermute (Equiv.swap (2 : Fin 4) (3 : Fin 4)) col5 = col6 := by
  decide
end N4Code
