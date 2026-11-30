-- Prove2me | solution 1 for N4Code.linear_w_i_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:40.763291+00:00
-- url     : https://prove2.me/submissions/248794ac-cc74-4fe4-8e6b-349b10844ea9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_fd.hex_f0.Thm_N4Code_linear_col_type

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} {i : ℕ} (y : Word (n3 + n5 + n6))
    (hi3 : i ≠ 3) (hi5 : i ≠ 5) (hi6 : i ≠ 6) :
    w_i (linearCode n3 n5 n6) i y = 0 := by
  unfold w_i weightOn
  rw [Finset.card_eq_zero]
  rw [Finset.filter_eq_empty_iff]
  intro t ht
  simp at ht
  rcases linear_col_type (n3 := n3) (n5 := n5) (n6 := n6) t with h3 | h5 | h6
  · exact False.elim (hi3 (ht.symm.trans h3))
  · exact False.elim (hi5 (ht.symm.trans h5))
  · exact False.elim (hi6 (ht.symm.trans h6))
end N4Code
