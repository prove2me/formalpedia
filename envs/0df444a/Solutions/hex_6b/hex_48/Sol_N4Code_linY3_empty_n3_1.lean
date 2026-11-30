-- Prove2me | solution 1 for N4Code.linY3_empty_n3_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:38:51.885859+00:00
-- url     : https://prove2.me/submissions/a3f2c0ce-0d03-40cf-9d0d-670298a77de8

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_43.hex_c4.Thm_N4Code_linear_count_3
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_a9.hex_00.Thm_N4Code_linear_count_6
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_ef.hex_ae.Thm_N4Code_linear_w3_pos_of_true
import Theorems.hex_a9.hex_0f.Thm_N4Code_linear_w3_lt_n3_of_false
import Theorems.hex_17.hex_28.Thm_N4Code_linY3_false_implies
import Theorems.hex_ca.hex_fe.Thm_N4Code_linY3_true_implies_2w3_le_n3
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : n3 = 1)
    (y : Word (n3 + n5 + n6)) (t : Fin (n3 + n5 + n6))
    (hcol : linearCode n3 n5 n6 t = col3) :
    ¬ linY3 (linearCode n3 n5 n6) t y := by
  intro hy
  by_cases ht : y t = true
  · have hw := linY3_true_implies_2w3_le_n3 y t hcol ht hy
    have hwpos : 1 ≤ w_i (linearCode n3 n5 n6) 3 y :=
      linear_w3_pos_of_true y t hcol ht
    omega
  · have ht' : y t = false := by simp [ht]
    have h := linY3_false_implies y t hcol ht' hy
    rcases h with ⟨he2, he0, he1⟩
    rw [linear_dRow2, linear_dRow3] at he2
    rw [linear_dRow2, linear_dRow0] at he0
    rw [linear_dRow2, linear_dRow1] at he1
    have hw3 : w_i (linearCode n3 n5 n6) 3 y = 0 := by
      have hlt : w_i (linearCode n3 n5 n6) 3 y < n3 :=
        linear_w3_lt_n3_of_false y t hcol ht'
      omega
    have hw3le : w_i (linearCode n3 n5 n6) 3 y ≤ n3 :=
      le_trans (w_i_le_count (linearCode n3 n5 n6) 3 y) (le_of_eq linear_count_3)
    have hw5le : w_i (linearCode n3 n5 n6) 5 y ≤ n5 :=
      le_trans (w_i_le_count (linearCode n3 n5 n6) 5 y) (le_of_eq linear_count_5)
    have hw6le : w_i (linearCode n3 n5 n6) 6 y ≤ n6 :=
      le_trans (w_i_le_count (linearCode n3 n5 n6) 6 y) (le_of_eq linear_count_6)
    omega
end N4Code
