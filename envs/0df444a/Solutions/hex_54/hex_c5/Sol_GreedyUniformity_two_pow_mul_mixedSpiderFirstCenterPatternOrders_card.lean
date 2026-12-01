-- Prove2me | solution 1 for GreedyUniformity.two_pow_mul_mixedSpiderFirstCenterPatternOrders_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:16:21.278832+00:00
-- url     : https://prove2.me/submissions/016c095d-c908-4b8a-a0e2-d61cf895868f

module
public import Definitions.hex_c0.hex_ae.Def_GreedyUniformity_MixedSpiderRelevant
public import Definitions.hex_25.hex_38.Def_GreedyUniformity_MixedSpiderExceptional
public import Theorems.hex_5c.hex_aa.Thm_GreedyUniformity_mixedSpiderFirstCenterPatternOrders_card_eq_empty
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
    (S T : Finset (Fin k)) :
    2 ^ k *
        (mixedSpiderFirstCenterPatternOrders (l := l) S T).card =
      (firstInFinsetOrders
        (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) center).card := by
  classical
  let R := mixedSpiderRelevant (l := l) S
  let hR : R.Nonempty := mixedSpiderRelevant_nonempty S
  let F := firstInFinsetOrders R hR center
  have hpart :
      F.card =
        ∑ U ∈ (Finset.univ : Finset (Finset (Fin k))),
          (mixedSpiderFirstCenterPatternOrders (l := l) S U).card := by
    simpa [F, R, hR, mixedSpiderFirstCenterPatternOrders] using
      (Finset.card_eq_sum_card_fiberwise
        (f := mixedSpiderArmPattern (k := k) (l := l))
        (s := F)
        (t := (Finset.univ : Finset (Finset (Fin k))))
        (by
          intro order horder
          simp))
  have heq :
      ∀ U : Finset (Fin k),
        (mixedSpiderFirstCenterPatternOrders (l := l) S U).card =
          (mixedSpiderFirstCenterPatternOrders (l := l) S ∅).card :=
    mixedSpiderFirstCenterPatternOrders_card_eq_empty S
  calc
    2 ^ k *
        (mixedSpiderFirstCenterPatternOrders (l := l) S T).card =
        2 ^ k *
          (mixedSpiderFirstCenterPatternOrders (l := l) S ∅).card := by
            rw [heq T]
    _ = ∑ U ∈ (Finset.univ : Finset (Finset (Fin k))),
          (mixedSpiderFirstCenterPatternOrders (l := l) S ∅).card := by
            simp
    _ = ∑ U ∈ (Finset.univ : Finset (Finset (Fin k))),
          (mixedSpiderFirstCenterPatternOrders (l := l) S U).card := by
            apply Finset.sum_congr rfl
            intro U hU
            rw [heq U]
    _ = F.card := hpart.symm
    _ = (firstInFinsetOrders
        (mixedSpiderRelevant (l := l) S)
        (mixedSpiderRelevant_nonempty S) center).card := rfl
end GreedyUniformity
