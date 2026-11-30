-- Prove2me | solution 1 for N4Code.linear_wsum_eq_hammingWeight
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:48:20.297136+00:00
-- url     : https://prove2.me/submissions/9012354f-866d-4028-bb1b-e913c5a783a9

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_bb.hex_43.Thm_N4Code_linear_row0_zero
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_f7.hex_d0.Thm_N4Code_bitXor_false
import Theorems.hex_97.hex_67.Thm_N4Code_dRow_eq_hammingDist


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 3 y + w_i (linearCode n3 n5 n6) 5 y +
        w_i (linearCode n3 n5 n6) 6 y = hammingWeight y := by
  rw [← linear_dRow0 y, dRow_eq_hammingDist, linear_row0_zero]
  unfold hammingDist
  rw [bitXor_false]
end N4Code
