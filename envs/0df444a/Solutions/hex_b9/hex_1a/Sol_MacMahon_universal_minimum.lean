-- Prove2me | solution 1 for MacMahon.universal_minimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:46:25.268269+00:00
-- url     : https://prove2.me/submissions/277d2a95-95ca-4bc7-94db-1edcf0bebae3

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_38.hex_71.Thm_MacMahon_total_rows
public import Theorems.hex_d2.hex_e9.Thm_MacMahon_universal_row_bound

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (h : Universal a) :
    12 ≤ total a := by
  have hb := universal_row_bound a hz h
  have ht := total_rows a
  norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ] at hb ht
  omega
end MacMahon
