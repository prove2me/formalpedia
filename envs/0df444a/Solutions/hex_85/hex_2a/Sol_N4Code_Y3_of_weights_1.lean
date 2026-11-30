-- Prove2me | solution 1 for N4Code.Y3_of_weights_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:25:12.321363+00:00
-- url     : https://prove2.me/submissions/10932b99-9a5f-4fed-af6f-35fde6d2aeb1

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_1a.hex_6a.Thm_N4Code_Y3_of_dRow2_eq_dRow0_le
import Theorems.hex_31.hex_82.Thm_N4Code_dRow03_columns07
import Theorems.hex_8f.hex_30.Thm_N4Code_dRow12_columns07
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (y : Word n)
    (hcol : C t = col1) (h07 : Columns07 C) (hyt : y t = true)
    (hEq : 2 * (w_i C 2 y + w_i C 3 y + w_i C 6 y + w_i C 7 y) =
        count C 2 + count C 3 + count C 6 + count C 7)
    (hLe2 : 2 * (w_i C 4 y + w_i C 5 y + w_i C 6 y + w_i C 7 y) ≤
        count C 4 + count C 5 + count C 6 + count C 7)
    (hLe4 : 2 * (w_i C 1 y + w_i C 3 y + w_i C 5 y + w_i C 7 y) ≤
        count C 1 + count C 3 + count C 5 + count C 7) :
    Y3 C t y := by
  rcases dRow03_columns07 C y h07 with ⟨hd0, hd3⟩
  rcases dRow12_columns07 C y h07 with ⟨hd1, hd2⟩
  have hw0 : w_i C 0 y ≤ count C 0 := w_i_le_count C 0 y
  have hw1 : w_i C 1 y ≤ count C 1 := w_i_le_count C 1 y
  have hw2 : w_i C 2 y ≤ count C 2 := w_i_le_count C 2 y
  have hw3 : w_i C 3 y ≤ count C 3 := w_i_le_count C 3 y
  have hw4 : w_i C 4 y ≤ count C 4 := w_i_le_count C 4 y
  have hw5 : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
  have hw6 : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
  have hw7 : w_i C 7 y ≤ count C 7 := w_i_le_count C 7 y
  have h20 : dRow C 2 y = dRow C 0 y := by
    rw [hd2, hd0]
    omega
  have h21 : dRow C 2 y ≤ dRow C 1 y := by
    rw [hd2, hd1]
    omega
  have h23 : dRow C 2 y ≤ dRow C 3 y := by
    rw [hd2, hd3]
    omega
  exact Y3_of_dRow2_eq_dRow0_le C t y hcol hyt h20 h21 h23
end N4Code
