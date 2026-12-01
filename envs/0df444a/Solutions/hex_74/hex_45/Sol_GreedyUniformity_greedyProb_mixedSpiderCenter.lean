-- Prove2me | solution 1 for GreedyUniformity.greedyProb_mixedSpiderCenter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:19:11.905454+00:00
-- url     : https://prove2.me/submissions/84b4a2dd-7f50-4d9c-9762-0309a1eb88cf

module
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Theorems.hex_65.hex_9a.Thm_GreedyUniformity_mixedSpiderExceptionalOrders_ratio
public import Theorems.hex_aa.hex_98.Thm_GreedyUniformity_fibreCount_mixedSpiderCenter
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_41.hex_8a.Thm_GreedyUniformity_mixedSpiderCenterFormula_eq_powerset_average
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
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution :
    greedyProb (mixedSpider k l) (mixedSpiderCenterSet k l) =
      mixedSpiderCenterFormula k l := by
  classical
  unfold greedyProb
  rw [fibreCount_mixedSpiderCenter]
  simp only [Nat.cast_sum]
  rw [Finset.sum_div]
  have hrat :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
          ((mixedSpiderExceptionalOrders (l := l) S).card : ℚ) /
            ((vertexOrders (V := MixedSpiderVertex k l)).card : ℚ)) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
          1 / ((2 ^ k : ℚ) * (l + 2 * S.card + 1 : ℚ)) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [mixedSpiderExceptionalOrders_ratio S]
  rw [hrat]
  have hfactor :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
          1 / ((2 ^ k : ℚ) * (l + 2 * S.card + 1 : ℚ))) =
        (1 / (2 ^ k : ℚ)) *
          ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
            1 / (l + 2 * S.card + 1 : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    have hN : (2 ^ k : ℚ) ≠ 0 := by positivity
    have hm : (l + 2 * S.card + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hN, hm]
  rw [hfactor]
  rw [mixedSpiderCenterFormula_eq_powerset_average]
  have huniv :
      (Finset.univ : Finset (Finset (Fin k))) =
        (Finset.univ : Finset (Fin k)).powerset := by
    ext S
    simp
  rw [huniv]
  simp only [mixedSpiderN, mixedSpiderDenom]
  push_cast
  rfl
end GreedyUniformity
