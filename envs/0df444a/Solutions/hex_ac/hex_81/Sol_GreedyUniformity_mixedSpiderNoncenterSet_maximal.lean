-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderNoncenterSet_maximal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:06:44.02865+00:00
-- url     : https://prove2.me/submissions/d2ac99da-1153-432c-9481-9cd9f9f73396

module
public import Definitions.hex_41.hex_94.Def_GreedyUniformity_MixedSpider
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Theorems.hex_eb.hex_68.Thm_GreedyUniformity_mixedSpiderNoncenterSet_independent
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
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
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_inner
attribute [local simp] GreedyUniformity.mixedSpider_adj_center_leaf
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_inner_outer_iff
attribute [local simp] GreedyUniformity.mixedSpider_adj_leaf_center
attribute [local simp] GreedyUniformity.mixedSpider_adj_outer_inner_iff
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_center_outer
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_inner_leaf
attribute [local simp] GreedyUniformity.mixedSpider_not_adj_outer_leaf



set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (S : Finset (Fin k)) :
    IsMaximalIndependent (mixedSpider k l) (mixedSpiderNoncenterSet (l := l) S) := by
  refine ⟨by simp, mixedSpiderNoncenterSet_independent S, ?_⟩
  intro w _ hw
  cases w with
  | center =>
      let r : Fin l := ⟨0, hl⟩
      exact ⟨leaf r, by simp, by simp⟩
  | inner i =>
      by_cases hi : i ∈ S
      · exact (hw (by simpa using hi)).elim
      · exact ⟨outer i, by simpa using hi, by simp⟩
  | outer i =>
      by_cases hi : i ∈ S
      · exact ⟨inner i, by simpa using hi, by simp⟩
      · exact (hw (by simpa using hi)).elim
  | leaf r =>
      exact (hw (by simp)).elim
end GreedyUniformity
