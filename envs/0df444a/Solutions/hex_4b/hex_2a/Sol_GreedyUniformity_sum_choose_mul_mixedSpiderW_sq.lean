-- Prove2me | solution 1 for GreedyUniformity.sum_choose_mul_mixedSpiderW_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:13:23.077147+00:00
-- url     : https://prove2.me/submissions/157b5d45-a48c-4b52-862b-544af9fe975f

module
public import Definitions.hex_a1.hex_aa.Def_GreedyUniformity_MixedSpiderBias
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Definitions.hex_41.hex_a5.Def_GreedyUniformity_MixedSpiderMoments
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
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℚ) * mixedSpiderW k j ^ 2) =
      (k : ℚ) * (2 ^ k : ℚ) := by
  induction k with
  | zero =>
      simp [mixedSpiderW]
  | succ k ih =>
      let f : ℕ → ℕ → ℚ := fun i j => ((i : ℚ) - (j : ℚ)) ^ 2
      have hsplit :=
        Finset.sum_choose_succ_mul (R := ℚ) f k
      have hleft :
          (∑ i ∈ Finset.range (k + 2),
              ((k + 1).choose i : ℚ) * mixedSpiderW (k + 1) i ^ 2) =
            ∑ i ∈ Finset.range (k + 2),
              ((k + 1).choose i : ℚ) * f i (k + 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hile : i ≤ k + 1 := by
          simpa [Finset.mem_range, Nat.lt_succ_iff] using hi
        simp only [f, mixedSpiderW]
        rw [Nat.cast_sub hile]
        ring
      rw [hleft, hsplit]
      rw [← Finset.sum_add_distrib]
      calc
        (∑ i ∈ Finset.range (k + 1),
            ((k.choose i : ℚ) * f i (k + 1 - i) +
              (k.choose i : ℚ) * f (i + 1) (k - i))) =
            ∑ i ∈ Finset.range (k + 1),
              (k.choose i : ℚ) *
                (2 * mixedSpiderW k i ^ 2 + 2) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hile : i ≤ k := by
                    simpa [Finset.mem_range, Nat.lt_succ_iff] using hi
                  have hile' : i ≤ k + 1 := Nat.le_trans hile (Nat.le_succ k)
                  simp only [f, mixedSpiderW]
                  rw [Nat.cast_sub hile, Nat.cast_sub hile']
                  push_cast
                  ring
        _ = 2 *
              (∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℚ) * mixedSpiderW k i ^ 2) +
            2 *
              (∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℚ)) := by
                  simp_rw [mul_add]
                  rw [Finset.sum_add_distrib]
                  rw [Finset.mul_sum, Finset.mul_sum]
                  apply congrArg₂ (· + ·)
                  · apply Finset.sum_congr rfl
                    intro i hi
                    ring
                  · apply Finset.sum_congr rfl
                    intro i hi
                    ring
        _ = 2 * ((k : ℚ) * (2 ^ k : ℚ)) +
            2 * (2 ^ k : ℚ) := by
              rw [ih]
              have hchoose :
                  (∑ i ∈ Finset.range (k + 1), (k.choose i : ℚ)) =
                    (2 ^ k : ℚ) := by
                exact_mod_cast Nat.sum_range_choose k
              rw [hchoose]
        _ = ((k + 1 : ℕ) : ℚ) * (2 ^ (k + 1) : ℚ) := by
              push_cast
              rw [pow_succ]
              ring
end GreedyUniformity
