-- Prove2me | solution 1 for MacMahon.cols_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:48:28.728163+00:00
-- url     : https://prove2.me/submissions/9064f282-a4b3-4618-996e-59d212463c9c

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_f1.hex_74.Thm_MacMahon_total_cols
public import Theorems.hex_41.hex_81.Thm_MacMahon_universal_col_bound
public import Theorems.hex_f9.hex_b7.Thm_MacMahon_eq_two_of_le_of_sum

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (ht : total a = 12) : ∀ i, col a i = 2 := by
  have hb : ∀ i, col a i ≤ 2 := by
    intro i
    have := universal_col_bound a hz h i
    omega
  exact eq_two_of_le_of_sum (col a) hb ((total_cols a).symm.trans ht)
end MacMahon
