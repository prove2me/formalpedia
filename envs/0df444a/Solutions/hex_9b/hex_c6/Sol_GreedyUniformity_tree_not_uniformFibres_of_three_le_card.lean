-- Prove2me | solution 1 for GreedyUniformity.tree_not_uniformFibres_of_three_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:14:21.461563+00:00
-- url     : https://prove2.me/submissions/914cf9f0-3a50-47fd-8582-9b7897dcb2d1

module
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Theorems.hex_91.hex_81.Thm_GreedyUniformity_tree_exists_pendantStar_of_three_le_card
public import Theorems.hex_39.hex_e1.Thm_GreedyUniformity_mem_pendantLeaves_iff
public import Theorems.hex_78.hex_c8.Thm_GreedyUniformity_not_uniformFibres_of_one_pendantLeaf
public import Theorems.hex_84.hex_81.Thm_GreedyUniformity_not_uniformFibres_of_two_pendantLeaves


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (hcard : 3 ≤ Fintype.card V) :
    ¬ UniformFibres G := by
  obtain ⟨x, y, z, hxy, hyz, hxz, _, hleaf⟩ :=
    tree_exists_pendantStar_of_three_le_card G hT hcard
  have hxL : x ∈ pendantLeaves G y z :=
    (mem_pendantLeaves_iff G).2 ⟨hxz, G.adj_symm hxy⟩
  by_cases hLcard : (pendantLeaves G y z).card = 1
  · exact not_uniformFibres_of_one_pendantLeaf
      G hyz hleaf hxL hLcard
  · have hpos : 0 < (pendantLeaves G y z).card :=
      Finset.card_pos.mpr ⟨x, hxL⟩
    have htwo : 1 < (pendantLeaves G y z).card := by omega
    rcases (Finset.one_lt_card).1 htwo with
      ⟨a, ha, b, hb, hab⟩
    by_cases hax : a = x
    · have hbx : b ≠ x := by
        intro h
        apply hab
        exact hax.trans h.symm
      exact not_uniformFibres_of_two_pendantLeaves
        G hyz hleaf hxL hb (Ne.symm hbx)
    · exact not_uniformFibres_of_two_pendantLeaves
        G hyz hleaf hxL ha (Ne.symm hax)
end GreedyUniformity
