-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderFormulaBias_tuned_eq_expectation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:12:18.706616+00:00
-- url     : https://prove2.me/submissions/c460a42d-9955-4d7d-b283-8391e204692c

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Theorems.hex_7d.hex_d9.Thm_GreedyUniformity_mixedSpider_tuned_A_add_W_pos
public import Theorems.hex_09.hex_8a.Thm_GreedyUniformity_mixedSpiderCenterFormula_tuned_sub_uniform
public import Theorems.hex_7a.hex_39.Thm_GreedyUniformity_abs_mixedSpiderNoncenterFormula_tuned_sub_uniform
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
    {k : ℕ} (hk : 0 < k) :
    mixedSpiderFormulaBias k (mixedSpiderTunedL k) =
      mixedSpiderTunedExpectation k := by
  unfold mixedSpiderFormulaBias mixedSpiderTunedExpectation
  rw [mixedSpiderCenterFormula_tuned_sub_uniform hk]
  have hcenter_nonneg :
      0 ≤ binomialAverageQ k
        (fun j =>
          mixedSpiderW k j ^ 2 /
            (mixedSpiderA k ^ 2 *
              (mixedSpiderA k + mixedSpiderW k j))) := by
    unfold binomialAverageQ
    apply mul_nonneg
    · positivity
    · apply Finset.sum_nonneg
      intro j hj
      apply mul_nonneg
      · positivity
      · have hjle : j ≤ k := by
          simpa [Finset.mem_range] using hj
        have hAW : 0 < mixedSpiderA k + mixedSpiderW k j :=
          mixedSpider_tuned_A_add_W_pos hjle
        exact div_nonneg (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (le_of_lt hAW))
  rw [abs_of_nonneg hcenter_nonneg]
  have hsum :
      (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℚ) *
            |mixedSpiderNoncenterFormula k (mixedSpiderTunedL k) j -
              mixedSpiderUniformMass k|) =
        binomialAverageQ k
          (fun j =>
            |mixedSpiderW k j| /
              (mixedSpiderA k *
                (mixedSpiderA k + mixedSpiderW k j))) := by
    unfold binomialAverageQ
    apply Eq.symm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ k := by
      simpa [Finset.mem_range] using hj
    rw [abs_mixedSpiderNoncenterFormula_tuned_sub_uniform hk hjle]
    ring
  rw [hsum]
end GreedyUniformity
