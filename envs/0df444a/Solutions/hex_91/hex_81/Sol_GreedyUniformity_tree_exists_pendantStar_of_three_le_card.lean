-- Prove2me | solution 1 for GreedyUniformity.tree_exists_pendantStar_of_three_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:01:54.435269+00:00
-- url     : https://prove2.me/submissions/c0154346-68c9-4b4d-adf9-948eb93a281e

module
public import Definitions.hex_25.hex_87.Def_GreedyUniformity_OneLeaf
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Theorems.hex_1a.hex_bb.Thm_GreedyUniformity_tree_maximalPath_pendantStar
public import Theorems.hex_2e.hex_2f.Thm_GreedyUniformity_mem_maximalIndependentSetsContaining_iff
public import Theorems.hex_da.hex_ad.Thm_GreedyUniformity_mem_maximalIndependentSetsExcluding_iff
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsContaining_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSetsExcluding_iff
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff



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
    ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ x ≠ z ∧ G.degree x = 1 ∧
        ∀ w : V, G.Adj y w → w ≠ z → G.degree w = 1 := by
  have hnotTop : G ≠ ⊤ := by
    intro htop
    have hac : (⊤ : SimpleGraph V).IsAcyclic := by
      simpa [htop] using hT.isAcyclic
    have hzero : (⊤ : SimpleGraph V).girth = 0 :=
      hac.girth_eq_zero
    have hthree : (⊤ : SimpleGraph V).girth = 3 := by
      apply SimpleGraph.girth_top
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast hcard
    omega
  obtain ⟨a, b, hab, hnadj⟩ :=
    (SimpleGraph.ne_top_iff_exists_not_adj).1 hnotTop
  obtain ⟨q, hq⟩ := hT.connected.exists_isPath a b
  have hqlen : 2 ≤ q.length := by
    have hzero : q.length ≠ 0 := by
      intro hz
      exact hab (SimpleGraph.Walk.exists_length_eq_zero_iff.1 ⟨q, hz⟩)
    have hone : q.length ≠ 1 := by
      intro ho
      exact hnadj (SimpleGraph.Walk.exists_length_eq_one_iff.1 ⟨q, ho⟩)
    omega
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u, v, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length G
  have hplen : 2 ≤ p.length :=
    hqlen.trans (hmax a b q hq)
  rcases tree_maximalPath_pendantStar G hT p hp hmax hplen with
    ⟨y, z, huy, hyz, huz, hdu, hleaf⟩
  exact ⟨u, y, z, huy, hyz, huz, hdu, hleaf⟩
end GreedyUniformity
