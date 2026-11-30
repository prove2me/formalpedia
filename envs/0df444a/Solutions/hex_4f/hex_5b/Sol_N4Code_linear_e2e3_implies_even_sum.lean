-- Prove2me | solution 1 for N4Code.linear_e2e3_implies_even_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:06.89017+00:00
-- url     : https://prove2.me/submissions/2f647709-7f2c-489a-803a-b6a4510cbd59

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6))
    (h : dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y =
      dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) :
    Even (n5 + n6) := by
  rw [linear_dRow2, linear_dRow3] at h
  have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 5 y) (le_of_eq linear_count_5)
  have hw6le : w_i (linearCode n3 n5 n6) 6 y ≤ n6 :=
    le_trans (w_i_le_count (linearCode n3 n5 n6) 6 y) (le_of_eq linear_count_6)
  refine ⟨w_i (linearCode n3 n5 n6) 5 y + n6 - w_i (linearCode n3 n5 n6) 6 y, ?_⟩
  omega
end N4Code
