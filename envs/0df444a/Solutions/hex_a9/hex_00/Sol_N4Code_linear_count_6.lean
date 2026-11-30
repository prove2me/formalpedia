-- Prove2me | solution 1 for N4Code.linear_count_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:06.302951+00:00
-- url     : https://prove2.me/submissions/0e94635c-1262-4a0b-8634-4015c31b7dfa

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c1.hex_49.Thm_N4Code_linear_fiber_6
import Theorems.hex_86.hex_a7.Thm_N4Code_card_fin_suffix
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} : count (linearCode n3 n5 n6) 6 = n6 := by
  rw [count_eq_card]
  change (fiber (linearCode n3 n5 n6) 6).card = n6
  rw [linear_fiber_6]
  rw [card_fin_suffix (a := n3 + n5) (n := n3 + n5 + n6) (by omega)]
  omega
end N4Code
