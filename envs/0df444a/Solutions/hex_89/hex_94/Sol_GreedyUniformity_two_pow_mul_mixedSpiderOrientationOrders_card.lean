-- Prove2me | solution 1 for GreedyUniformity.two_pow_mul_mixedSpiderOrientationOrders_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:15:16.089143+00:00
-- url     : https://prove2.me/submissions/05ae3473-3329-4197-b7c7-c350c7869ba0

module
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Definitions.hex_4e.hex_c4.Def_GreedyUniformity_OrderCount
public import Definitions.hex_10.hex_e2.Def_GreedyUniformity_MixedSpiderOrderCount
public import Theorems.hex_e4.hex_0b.Thm_GreedyUniformity_mixedSpiderArmFlip_center
public import Theorems.hex_34.hex_94.Thm_GreedyUniformity_mixedSpiderArmFlip_leaf
public import Theorems.hex_12.hex_4a.Thm_GreedyUniformity_mem_mixedSpiderArmPattern_iff
public import Theorems.hex_af.hex_12.Thm_GreedyUniformity_mixedSpiderOrientationOrders_card_eq_empty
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


attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_center
attribute [local simp] GreedyUniformity.mixedSpiderArmFlip_leaf
attribute [local simp] GreedyUniformity.mem_mixedSpiderArmPattern_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
open MixedSpiderVertex
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (S : Finset (Fin k)) :
    2 ^ k * (mixedSpiderOrientationOrders (l := l) S).card =
      (vertexOrders (V := MixedSpiderVertex k l)).card := by
  classical
  have hpart :
      (vertexOrders (V := MixedSpiderVertex k l)).card =
        ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))),
          (mixedSpiderOrientationOrders (l := l) T).card := by
    simpa [mixedSpiderOrientationOrders] using
      (Finset.card_eq_sum_card_fiberwise
        (f := mixedSpiderArmPattern (k := k) (l := l))
        (s := vertexOrders (V := MixedSpiderVertex k l))
        (t := (Finset.univ : Finset (Finset (Fin k))))
        (by
          intro order horder
          simp))
  have heq :
      ∀ T : Finset (Fin k),
        (mixedSpiderOrientationOrders (l := l) T).card =
          (mixedSpiderOrientationOrders (l := l) ∅).card :=
    mixedSpiderOrientationOrders_card_eq_empty (l := l)
  calc
    2 ^ k * (mixedSpiderOrientationOrders (l := l) S).card =
        2 ^ k * (mixedSpiderOrientationOrders (l := l) ∅).card := by
          rw [heq S]
    _ = ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))),
          (mixedSpiderOrientationOrders (l := l) ∅).card := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_finset, Fintype.card_fin]
          norm_cast
    _ = ∑ T ∈ (Finset.univ : Finset (Finset (Fin k))),
          (mixedSpiderOrientationOrders (l := l) T).card := by
          apply Finset.sum_congr rfl
          intro T hT
          rw [heq T]
    _ = (vertexOrders (V := MixedSpiderVertex k l)).card := hpart.symm
end GreedyUniformity
