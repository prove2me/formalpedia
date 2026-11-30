-- Prove2me | solution 1 for SYK.CLT.Setting.norm_sq_hermiteDegreeProjection_le_even_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:03.820357+00:00
-- url     : https://prove2.me/submissions/9b1e75ab-db45-40f1-ac07-13d53ea0a453

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_dd.hex_8b.Thm_SYK_CLT_Setting_abs_inner_hermiteLp_YGaussianLp_le
public import Theorems.hex_ad.hex_6f.Thm_SYK_CLT_Setting_inner_hermiteLp_ZGaussianLp_eq_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree
public import Theorems.hex_ec.hex_30.Thm_SYK_GaussianChaos_norm_sq_hermiteDegreeProjection
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_80.hex_c4.Thm_SYK_gibbsOperator_zero
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
public import Theorems.hex_c4.hex_2e.Thm_SYK_normalizedHamiltonian_zero
public import Theorems.hex_71.hex_ee.Thm_SYK_normalizedTrace_one
public import Theorems.hex_63.hex_2c.Thm_SYK_partitionFunction_zero
public import Theorems.hex_5d.hex_7b.Thm_SYK_standardGaussianMeasure_eq_onEuclidean
attribute [local simp] SYK.CLT.Setting.Y_zero
attribute [local simp] SYK.CLT.Setting.logFluctuation_zero
attribute [local simp] SYK.CLT.Setting.meanLogZ_zero
attribute [local simp] SYK.CLT.Setting.meanZ_zero
attribute [local simp] SYK.CLT.Setting.relativeFluctuation_zero
attribute [local simp] SYK.CLT.Setting.varianceZ_zero
attribute [local simp] SYK.CLT.partitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero
attribute [local simp] SYK.CLT.realPartitionFunction_zero_coupling
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
attribute [local simp] SYK.gibbsOperator_zero
attribute [local simp] SYK.length_orderedIndices
attribute [local simp] SYK.normalizedHamiltonian_zero
attribute [local simp] SYK.normalizedTrace_one
attribute [local simp] SYK.partitionFunction_zero
attribute [local simp] SYK.standardGaussianMeasure_eq_onEuclidean


section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.inner_hermiteLp_YGaussianLp_eq_zero_of_odd
    {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (α : InteractionIndex (S.N n) q → ℕ) (hα : IsOddMultiIndex α) :
    ⟪hermiteLp α, S.YGaussianLp β n⟫_ℝ = 0 := by
  rw [Setting.YGaussianLp, inner_smul_right,
    S.inner_hermiteLp_ZGaussianLp_eq_zero β n α hα, mul_zero]
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
open scoped Classical
namespace SYK.CLT
namespace Setting
theorem _root_.solution
    {q : ℕ} (S : Setting q) (β : ℝ) (n r : ℕ) :
    ‖hermiteDegreeProjection r (S.YGaussianLp β n)‖ ^ 2 ≤
      (β ^ 2 * couplingScale (S.params n) ^ 2) ^ r *
        ∑ α ∈ (multiIndicesOfDegree
          (ι := InteractionIndex (S.N n) q) r).filter IsEvenMultiIndex,
          (∏ I : InteractionIndex (S.N n) q, ((α I).factorial : ℝ))⁻¹ := by
  classical
  rw [norm_sq_hermiteDegreeProjection]
  let s := multiIndicesOfDegree (ι := InteractionIndex (S.N n) q) r
  have hrestrict :
      (∑ α ∈ s, |⟪hermiteLp α, S.YGaussianLp β n⟫_ℝ| ^ 2 /
          ∏ I, ((α I).factorial : ℝ)) =
        ∑ α ∈ s.filter IsEvenMultiIndex,
          |⟪hermiteLp α, S.YGaussianLp β n⟫_ℝ| ^ 2 /
            ∏ I, ((α I).factorial : ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro α hαs hαfilter
    have hodd : IsOddMultiIndex α := by
      change ¬ IsEvenMultiIndex α
      simpa only [Finset.mem_filter, hαs, true_and] using hαfilter
    rw [S.inner_hermiteLp_YGaussianLp_eq_zero_of_odd β n α hodd]
    simp
  rw [hrestrict, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro α hα
  have hdegree : ∑ I, α I = r := by
    have hs : α ∈ multiIndicesOfDegree r := (Finset.mem_filter.mp hα).1
    exact (mem_multiIndicesOfDegree r α).mp hs
  have hcoeff := S.abs_inner_hermiteLp_YGaussianLp_le β n α
  rw [hdegree] at hcoeff
  have hnum : |⟪hermiteLp α, S.YGaussianLp β n⟫_ℝ| ^ 2 ≤
      (β ^ 2 * couplingScale (S.params n) ^ 2) ^ r := by
    calc
      _ ≤ ((|β| * couplingScale (S.params n)) ^ r) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcoeff 2
      _ = _ := by
        rw [pow_two, ← mul_pow, ← sq_abs]
        ring
  have hfac : 0 ≤ ∏ I : InteractionIndex (S.N n) q,
      ((α I).factorial : ℝ) := (hermiteFactorial_pos α).le
  simpa only [div_eq_mul_inv] using
    mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr hfac)
end Setting
end SYK.CLT
