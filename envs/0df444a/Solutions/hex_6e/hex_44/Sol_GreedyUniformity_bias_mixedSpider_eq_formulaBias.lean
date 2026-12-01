-- Prove2me | solution 1 for GreedyUniformity.bias_mixedSpider_eq_formulaBias
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:20:07.896161+00:00
-- url     : https://prove2.me/submissions/09e72768-3f87-4ccf-811b-72beb0b9c60c

module
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Theorems.hex_ae.hex_29.Thm_GreedyUniformity_mixedSpiderCenterSet_not_mem_noncenter_image
public import Theorems.hex_7a.hex_c7.Thm_GreedyUniformity_mixedSpider_uniform_denominator
public import Theorems.hex_74.hex_45.Thm_GreedyUniformity_greedyProb_mixedSpiderCenter
public import Theorems.hex_11.hex_66.Thm_GreedyUniformity_greedyProb_mixedSpiderNoncenter
public import Theorems.hex_f6.hex_a7.Thm_GreedyUniformity_inner_mem_mixedSpiderRelevant_iff
public import Theorems.hex_3f.hex_46.Thm_GreedyUniformity_leaf_mem_mixedSpiderRelevant
public import Theorems.hex_2d.hex_5b.Thm_GreedyUniformity_maximalIndependentSets_mixedSpider_eq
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
public import Theorems.hex_27.hex_14.Thm_GreedyUniformity_mixedSpider_sum_powerset_by_card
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
theorem _root_.solution
    (hl : 0 < l) :
    bias (mixedSpider k l) = mixedSpiderFormulaBias k l := by
  classical
  unfold bias mixedSpiderFormulaBias
  rw [mixedSpider_uniform_denominator hl]
  rw [maximalIndependentSets_mixedSpider_eq hl]
  rw [Finset.sum_insert mixedSpiderCenterSet_not_mem_noncenter_image]
  rw [greedyProb_mixedSpiderCenter]
  have hmap :
      (∑ I ∈
          (Finset.univ : Finset (Finset (Fin k))).map
            (mixedSpiderNoncenterEmbedding (k := k) (l := l)),
          |greedyProb (mixedSpider k l) I - mixedSpiderUniformMass k|) =
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))),
          |mixedSpiderNoncenterFormula k l S.card -
            mixedSpiderUniformMass k| := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro S hS
    change
      |greedyProb (mixedSpider k l)
          (mixedSpiderNoncenterSet (l := l) S) -
          mixedSpiderUniformMass k| =
        |mixedSpiderNoncenterFormula k l S.card -
          mixedSpiderUniformMass k|
    rw [greedyProb_mixedSpiderNoncenter hl S]
  rw [hmap]
  have huniv :
      (Finset.univ : Finset (Finset (Fin k))) =
        (Finset.univ : Finset (Fin k)).powerset := by
    ext S
    simp
  rw [huniv]
  rw [mixedSpider_sum_powerset_by_card k
    (fun j =>
      |mixedSpiderNoncenterFormula k l j -
        mixedSpiderUniformMass k|)]
end GreedyUniformity
