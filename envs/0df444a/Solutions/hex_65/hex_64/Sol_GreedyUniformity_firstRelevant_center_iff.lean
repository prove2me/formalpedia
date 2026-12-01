-- Prove2me | solution 1 for GreedyUniformity.firstRelevant_center_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:14:15.434472+00:00
-- url     : https://prove2.me/submissions/6b142ef1-7d09-4ca4-8e30-3a3e9f3e50db

module
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Theorems.hex_71.hex_be.Thm_GreedyUniformity_precedes_trans_of_isVertexOrder
public import Theorems.hex_32.hex_01.Thm_GreedyUniformity_firstInFinset_eq_iff
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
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
    {S : Finset (Fin k)} {order : List (MixedSpiderVertex k l)}
    (horder : IsVertexOrder order)
    (hpat : mixedSpiderArmPattern order = S) :
    firstInFinset (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) order = center ↔
      (∀ r : Fin l, Precedes order center (leaf r)) ∧
      (∀ i ∈ S, Precedes order center (inner i)) := by
  constructor
  · intro hfirst
    have hall :=
      ((firstInFinset_eq_iff
        (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) horder center).1 hfirst).2
    refine ⟨?_, ?_⟩
    · intro r
      exact hall (leaf r) (by simp)
        (by simp : (leaf r : MixedSpiderVertex k l) ≠ center)
    · intro i hi
      exact hall (inner i) (by simpa using hi)
        (by simp : (inner i : MixedSpiderVertex k l) ≠ center)
  · rintro ⟨hleaf, hinner⟩
    apply (firstInFinset_eq_iff
      (mixedSpiderRelevant (l := l) S)
      (mixedSpiderRelevant_nonempty S) horder center).2
    refine ⟨by simp, ?_⟩
    intro z hz hzc
    cases z with
    | center => exact (hzc rfl).elim
    | inner i =>
        have hi : i ∈ S := by simpa using hz
        exact hinner i hi
    | outer i =>
        have hi : i ∈ S := by simpa using hz
        have hci := hinner i hi
        have hio :
            Precedes order (inner i) (outer i) := by
          have hm : i ∈ mixedSpiderArmPattern order := by simpa [hpat]
          exact (mem_mixedSpiderArmPattern_iff order i).1 hm
        exact precedes_trans_of_isVertexOrder horder hci hio
    | leaf r =>
        exact hleaf r
end GreedyUniformity
