-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_armPatterns_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:14:25.340708+00:00
-- url     : https://prove2.me/submissions/78bdf022-ff91-4dac-aba6-44c215f5c2bf

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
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
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    (k j : ℕ) :
    ((Finset.univ : Finset (Finset (Fin k))).filter
      (fun S => S.card = j)).card = k.choose j := by
  simpa using Finset.card_powersetCard j (Finset.univ : Finset (Fin k))
end GreedyUniformity
