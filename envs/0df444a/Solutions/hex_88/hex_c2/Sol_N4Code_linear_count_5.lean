-- Prove2me | solution 1 for N4Code.linear_count_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:10.835647+00:00
-- url     : https://prove2.me/submissions/a467f3cd-25ef-4ad4-9fe8-b5cb5ca916ec

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_21.hex_eb.Thm_N4Code_linear_fiber_5
import Theorems.hex_1f.hex_1b.Thm_N4Code_card_fin_interval
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} : count (linearCode n3 n5 n6) 5 = n5 := by
  rw [count_eq_card]
  change (fiber (linearCode n3 n5 n6) 5).card = n5
  rw [linear_fiber_5]
  exact card_fin_interval (a := n3) (m := n5) (n := n3 + n5 + n6) (by omega)
end N4Code
