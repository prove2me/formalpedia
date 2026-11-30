-- Prove2me | solution 1 for N4Code.linear_dRow1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:34.410859+00:00
-- url     : https://prove2.me/submissions/5a90a39a-0462-488c-9ec0-986101e23b5b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_7c.hex_7e.Thm_N4Code_linear_dRow_eq

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y =
      w_i (linearCode n3 n5 n6) 3 y +
        (n5 - w_i (linearCode n3 n5 n6) 5 y) +
          (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
  rw [linear_dRow_eq]
  have ht3 : (3).testBit 2 = false := by decide
  have ht5 : (5).testBit 2 = true := by decide
  have ht6 : (6).testBit 2 = true := by decide
  simp [ht3, ht5, ht6, add_assoc]
end N4Code
