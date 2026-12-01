-- Prove2me | solution 1 for GreedyUniformity.priorityCertificate_mixedSpiderCenter_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:34.632486+00:00
-- url     : https://prove2.me/submissions/c48ea4d1-ce0d-420f-9d35-e109c71f5cc5

module
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_6e.hex_13.Thm_GreedyUniformity_mixedSpiderCenterSet_maximal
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
    (order : List (MixedSpiderVertex k l)) :
    PriorityCertificate (mixedSpider k l)
        (mixedSpiderCenterSet k l) order ↔
      MixedSpiderCenterOrderCertificate order := by
  constructor
  · rintro ⟨horder, hmax, hprio⟩
    refine ⟨horder, ?_, ?_⟩
    · intro r
      have hleaf : leaf r ∉ mixedSpiderCenterSet k l := by simp
      rcases hprio hleaf with ⟨u, hu, hadj, hprec⟩
      have huEq : u = center := (mixedSpider_adj_leaf_iff u r).1 hadj
      simpa [huEq] using hprec
    · intro i
      have hinner : inner i ∉ mixedSpiderCenterSet k l := by simp
      rcases hprio hinner with ⟨u, hu, hadj, hprec⟩
      rcases (mixedSpider_adj_inner_iff u i).1 hadj with huEq | huEq
      · left
        simpa [huEq] using hprec
      · right
        simpa [huEq] using hprec
  · rintro ⟨horder, hleaf, hinner⟩
    refine ⟨horder, mixedSpiderCenterSet_maximal, ?_⟩
    intro w hw
    cases w with
    | center =>
        exact (hw (by simp)).elim
    | inner i =>
        rcases hinner i with hci | hoi
        · exact ⟨center, by simp, by simp, hci⟩
        · exact ⟨outer i, by simp, by simp, hoi⟩
    | outer i =>
        exact (hw (by simp)).elim
    | leaf r =>
        exact ⟨center, by simp, by simp, hleaf r⟩
end GreedyUniformity
