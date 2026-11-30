-- Prove2me | solution 1 for MacMahon.normalized_triangle_closes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:16:05.78913+00:00
-- url     : https://prove2.me/submissions/8e06e848-85fc-4e3c-b507-6e43f102a993

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (hr : ∀ i, row a i = 2) (hs : ∀ i j, a (i,j) = a (j,i))
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p)
    (h01 : a (0,1) = 1) (h02 : a (0,2) = 1) : a (1,2) = 1 := by
  norm_num [DiagonalZero, row, Fin.forall_fin_succ, Fin.sum_univ_succ] at hz hr hs
  norm_num [Fin.forall_fin_succ, winner, twoTriangles, triple,
    Fintype.sum_prod_type, Fin.sum_univ_succ, -add_pos_iff] at hp
  have s3 : (Fin.succ 2 : Label) = 3 := rfl
  have s4 : ((Fin.succ 2).succ : Label) = 4 := rfl
  have s5 : ((Fin.succ 2).succ.succ : Label) = 5 := rfl
  simp only [s3, s4, s5] at hz hr hs hp
  norm_num [Fin.ext_iff, Fin.val_succ, -add_pos_iff] at hp
  omega
end MacMahon
