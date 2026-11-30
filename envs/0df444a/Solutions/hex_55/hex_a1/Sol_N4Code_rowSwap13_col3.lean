-- Prove2me | solution 1 for N4Code.rowSwap13_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:46.965185+00:00
-- url     : https://prove2.me/submissions/928a4966-73fe-4258-9960-cf1d6813e06d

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
    rowPermute (Equiv.swap ⟨1, by decide⟩ ⟨3, by decide⟩) col3 = col6 := by
  ext j
  fin_cases j <;> simp [rowPermute, col3, col6, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne]
end N4Code
