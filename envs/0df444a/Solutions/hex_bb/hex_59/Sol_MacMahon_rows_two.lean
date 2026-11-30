-- Prove2me | solution 1 for MacMahon.rows_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:46:22.912139+00:00
-- url     : https://prove2.me/submissions/5b4f26e4-a64e-4e66-8ce5-80017838c25d

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_38.hex_71.Thm_MacMahon_total_rows
public import Theorems.hex_d2.hex_e9.Thm_MacMahon_universal_row_bound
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
    (ht : total a = 12) : ∀ i, row a i = 2 := by
  have hb : ∀ i, row a i ≤ 2 := by
    intro i
    have := universal_row_bound a hz h i
    omega
  exact eq_two_of_le_of_sum (row a) hb ((total_rows a).symm.trans ht)
end MacMahon
