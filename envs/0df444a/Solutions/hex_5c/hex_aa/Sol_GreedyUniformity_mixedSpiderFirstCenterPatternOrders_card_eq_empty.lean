-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderFirstCenterPatternOrders_card_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:24.045161+00:00
-- url     : https://prove2.me/submissions/f1b5c046-ea06-4348-865b-e947350fd147

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Theorems.hex_68.hex_5f.Thm_GreedyUniformity_mem_mixedSpiderFirstCenterPatternOrders_iff
public import Theorems.hex_47.hex_cf.Thm_GreedyUniformity_armPattern_map_flip_empty_eq_self
public import Theorems.hex_89.hex_6a.Thm_GreedyUniformity_armPattern_map_flip_self_eq_empty
public import Theorems.hex_37.hex_31.Thm_GreedyUniformity_firstRelevant_center_map_armFlip
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
public import Theorems.hex_79.hex_39.Thm_GreedyUniformity_map_equiv_isVertexOrder
public import Theorems.hex_de.hex_a7.Thm_GreedyUniformity_map_mixedSpiderArmFlip_twice
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_a8.hex_74.Thm_GreedyUniformity_mixedSpider_adj_center_inner
public import Theorems.hex_d5.hex_8e.Thm_GreedyUniformity_mixedSpider_adj_center_leaf
public import Theorems.hex_ef.hex_3f.Thm_GreedyUniformity_mixedSpider_adj_inner_center
public import Theorems.hex_7d.hex_8d.Thm_GreedyUniformity_mixedSpider_adj_inner_outer_iff
public import Theorems.hex_97.hex_c1.Thm_GreedyUniformity_mixedSpider_adj_leaf_center
public import Theorems.hex_62.hex_ba.Thm_GreedyUniformity_mixedSpider_adj_outer_inner_iff
public import Theorems.hex_dc.hex_5a.Thm_GreedyUniformity_mixedSpider_not_adj_center_outer
public import Theorems.hex_b2.hex_7b.Thm_GreedyUniformity_mixedSpider_not_adj_inner_leaf
public import Theorems.hex_a7.hex_84.Thm_GreedyUniformity_mixedSpider_not_adj_outer_leaf
public import Theorems.hex_4c.hex_50.Thm_GreedyUniformity_outer_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.inner_mem_mixedSpiderRelevant_iff
attribute [local simp] GreedyUniformity.leaf_mem_mixedSpiderRelevant
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff
attribute [local simp] GreedyUniformity.mem_mixedSpiderArmPattern_iff
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_center
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf
attribute [local simp] GreedyUniformity.outer_mem_mixedSpiderRelevant_iff



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S T : Finset (Fin k)) :
    (mixedSpiderFirstCenterPatternOrders (l := l) S T).card =
      (mixedSpiderFirstCenterPatternOrders (l := l) S ∅).card := by
  classical
  let σ := mixedSpiderArmFlip (l := l) T
  apply Finset.card_bij (fun order _ => order.map σ)
  · intro order hmem
    rcases (mem_mixedSpiderFirstCenterPatternOrders_iff).1 hmem with
      ⟨horder, hfirst, hpat⟩
    apply (mem_mixedSpiderFirstCenterPatternOrders_iff).2
    refine ⟨map_equiv_isVertexOrder σ horder, ?_, ?_⟩
    · simpa [σ] using firstRelevant_center_map_armFlip S T horder hfirst
    · exact armPattern_map_flip_self_eq_empty horder hpat
  · intro a ha b hb hab
    exact (List.map_injective_iff.mpr σ.injective) hab
  · intro order hmem
    rcases (mem_mixedSpiderFirstCenterPatternOrders_iff).1 hmem with
      ⟨horder, hfirst, hpat⟩
    refine ⟨order.map σ, ?_, ?_⟩
    · apply (mem_mixedSpiderFirstCenterPatternOrders_iff).2
      refine ⟨map_equiv_isVertexOrder σ horder, ?_, ?_⟩
      · simpa [σ] using firstRelevant_center_map_armFlip S T horder hfirst
      · exact armPattern_map_flip_empty_eq_self horder hpat
    · simpa [σ] using map_mixedSpiderArmFlip_twice T order
end GreedyUniformity
