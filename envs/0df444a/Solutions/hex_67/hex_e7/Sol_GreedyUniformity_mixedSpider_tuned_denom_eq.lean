-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_tuned_denom_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:07:27.044359+00:00
-- url     : https://prove2.me/submissions/c0ce943c-2478-436c-9351-fd72e3a293c5

module
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Definitions.hex_86.hex_02.Def_GreedyUniformity_MixedSpiderTuned
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow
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
    {k j : ℕ} (hj : j ≤ k) :
    (mixedSpiderDenom (mixedSpiderTunedL k) j : ℚ) =
      mixedSpiderA k + mixedSpiderW k j := by
  have hk : k ≤ 2 ^ k := Nat.le_of_lt (mixedSpider_nat_lt_two_pow k)
  simp only [mixedSpiderDenom, mixedSpiderTunedL, mixedSpiderA, mixedSpiderW]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_sub hk]
  norm_num
  ring
end GreedyUniformity
