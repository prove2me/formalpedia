-- Prove2me | solution 1 for MacMahon.universal_pair_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:31:20.021103+00:00
-- url     : https://prove2.me/submissions/daff1d9b-ea6b-4818-8de7-84f232497ebf

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_65.hex_67.Thm_MacMahon_usable_count_identity
public import Theorems.hex_cf.hex_fa.Thm_MacMahon_builds_usable_bound


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (i j : Label) (hij : i ≠ j) :
    row a i + col a j + a (j,i) + 8 ≤ total a + 2*a (i,j) := by
  have := builds_usable_bound a i j hij (h i j hij)
  have := usable_count_identity a hz i j hij
  omega
end MacMahon
