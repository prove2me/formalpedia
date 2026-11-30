-- Prove2me | solution 1 for N4Code.rowSwap23_col6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:40.287293+00:00
-- url     : https://prove2.me/submissions/2e107f66-903c-4841-b8c0-77fcbe228a69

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
    rowPermute (Equiv.swap ⟨2, by decide⟩ ⟨3, by decide⟩) col6 = col5 := by
  ext j
  fin_cases j <;> simp [rowPermute, col5, col6, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne]
end N4Code
