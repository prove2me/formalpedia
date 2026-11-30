-- Prove2me | solution 1 for NUS.DepartingSystem.row_sub_mem_colLat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:16:44.664586+00:00
-- url     : https://prove2.me/submissions/2a85ef53-feb9-4ad4-be85-d40ca621b8c0

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_f5.hex_9c.Thm_NUS_DepartingSystem_row_mem_colLat

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (D : DepartingSystem P B)
    (e e' : OrderedDistinct V) :
    D.row e - D.row e' ∈ S.colLat P :=
  (S.colLat P).sub_mem (D.row_mem_colLat e) (D.row_mem_colLat e')
end NUS.DepartingSystem
