-- Prove2me | solution 1 for NUS.LiveBlocks.mass_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:35:09.028407+00:00
-- url     : https://prove2.me/submissions/e91a532d-6e2e-43b7-8e31-c3a86d407e72

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_8a.hex_89.Thm_NUS_LiveBlocks_disjoint

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace LiveBlocks
theorem _root_.solution {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (B : LiveBlocks n V) : B.mass ≤ n := by
  classical
  have hd : (↑(Finset.univ : Finset V) : Set V).PairwiseDisjoint B.block := by
    intro i hi j hj hij
    exact B.disjoint hij
  calc
    B.mass = (Finset.univ.biUnion B.block).card := (Finset.card_biUnion hd).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = n := Fintype.card_fin n
end LiveBlocks
end NUS
