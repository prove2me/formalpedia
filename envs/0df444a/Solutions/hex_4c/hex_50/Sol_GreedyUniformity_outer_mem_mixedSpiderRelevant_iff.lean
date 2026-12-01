-- Prove2me | solution 1 for GreedyUniformity.outer_mem_mixedSpiderRelevant_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:11:35.353008+00:00
-- url     : https://prove2.me/submissions/f8d2df68-8125-45e8-ba8b-c5e7edaed1f7

module
public import Definitions.hex_fb.hex_d6.Def_GreedyUniformity_FirstInFinset
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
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


attribute [local simp] GreedyUniformity.inner_mem_mixedSpiderRelevant_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) (i : Fin k) :
    outer i ∈ mixedSpiderRelevant (l := l) S ↔ i ∈ S := by
  classical
  change outer i ∈
      insert center
        ((S.map (mixedSpiderInnerEmbedding (k := k) (l := l))) ∪
          ((S.map (mixedSpiderOuterEmbedding (k := k) (l := l))) ∪
            ((Finset.univ : Finset (Fin l)).map
              (mixedSpiderLeafEmbedding (k := k) (l := l))))) ↔
    i ∈ S
  constructor
  · intro h
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union] at h
    rcases h with hcenter | hinner | houter | hleaf
    · cases hcenter
    · rcases Finset.mem_map.1 hinner with ⟨w, hwS, hw⟩
      change inner w = outer i at hw
      cases hw
    · rcases Finset.mem_map.1 houter with ⟨w, hwS, hw⟩
      change outer w = outer i at hw
      have hwi : w = i := MixedSpiderVertex.outer.inj hw
      simpa [hwi] using hwS
    · rcases Finset.mem_map.1 hleaf with ⟨w, hwS, hw⟩
      change leaf w = outer i at hw
      cases hw
  · intro hi
    rw [Finset.mem_insert, Finset.mem_union, Finset.mem_union]
    exact Or.inr (Or.inr (Or.inl (Finset.mem_map.2 ⟨i, hi, rfl⟩)))
end GreedyUniformity
