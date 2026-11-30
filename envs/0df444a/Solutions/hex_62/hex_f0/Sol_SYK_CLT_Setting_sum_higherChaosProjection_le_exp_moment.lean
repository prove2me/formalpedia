-- Prove2me | solution 1 for SYK.CLT.Setting.sum_higherChaosProjection_le_exp_moment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:11:29.832771+00:00
-- url     : https://prove2.me/submissions/9d375bdc-807f-43f2-9e66-a4499c3c7fa4

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
public import Theorems.hex_2b.hex_c7.Thm_SYK_CLT_Setting_norm_sq_hermiteDegreeProjection_le_rademacher_moment
public import Theorems.hex_d5.hex_48.Thm_SYK_CLT_Rademacher_radE_const_mul
public import Theorems.hex_bf.hex_36.Thm_SYK_CLT_Rademacher_radE_mono
public import Theorems.hex_fc.hex_5d.Thm_SYK_CLT_Rademacher_radE_sum
public import Theorems.hex_ff.hex_9d.Thm_SYK_CLT_Setting_Y_zero
public import Theorems.hex_b5.hex_f6.Thm_SYK_CLT_Setting_logFluctuation_zero
public import Theorems.hex_22.hex_81.Thm_SYK_CLT_Setting_meanLogZ_zero
public import Theorems.hex_f0.hex_15.Thm_SYK_CLT_Setting_meanZ_zero
public import Theorems.hex_eb.hex_e8.Thm_SYK_CLT_Setting_relativeFluctuation_zero
public import Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
public import Theorems.hex_29.hex_82.Thm_SYK_CLT_partitionFunction_zero
public import Theorems.hex_48.hex_50.Thm_SYK_CLT_realPartitionFunction_zero
public import Theorems.hex_4c.hex_29.Thm_SYK_CLT_realPartitionFunction_zero_coupling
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
private theorem exp_tail_range_le (u : ℝ) (hu : 0 ≤ u) (m : ℕ) :
    (∑ k ∈ Finset.range m, u ^ (k + 3) / ((k + 3).factorial : ℝ)) ≤
      u ^ 3 / 6 * Real.exp u := by
  calc
    _ ≤ ∑ k ∈ Finset.range m, (u ^ 3 / 6) *
        (u ^ k / (k.factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have hfacNat : k.factorial * (3).factorial ≤ (k + 3).factorial :=
        Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add k 3)
      norm_num at hfacNat
      have hfac : (6 : ℝ) * (k.factorial : ℝ) ≤ ((k + 3).factorial : ℝ) := by
        exact_mod_cast (by simpa [mul_comm] using hfacNat)
      calc
        u ^ (k + 3) / ((k + 3).factorial : ℝ) ≤
            u ^ (k + 3) / (6 * (k.factorial : ℝ)) := by gcongr
        _ = (u ^ 3 / 6) * (u ^ k / (k.factorial : ℝ)) := by
          rw [show k + 3 = 3 + k by omega, pow_add]
          ring
    _ = u ^ 3 / 6 * ∑ k ∈ Finset.range m, u ^ k / (k.factorial : ℝ) := by
      rw [Finset.mul_sum]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hu m) (by positivity)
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
namespace SYK.CLT
namespace Setting
theorem _root_.solution
    {q : ℕ} (S : Setting q) (β : ℝ) (n m : ℕ) :
    (∑ k ∈ Finset.range m,
      ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) ≤
      ((β ^ 2 * couplingScale (S.params n) ^ 2) ^ 3 / 6) *
        Rademacher.radE (S.N n) (fun ε =>
          |Rademacher.chaos (S.N n) q ε| ^ 3 *
            Real.exp ((β ^ 2 * couplingScale (S.params n) ^ 2) *
              |Rademacher.chaos (S.N n) q ε|)) := by
  let t := β ^ 2 * couplingScale (S.params n) ^ 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  change (∑ k ∈ Finset.range m,
      ‖hermiteDegreeProjection (k + 3) (S.YGaussianLp β n)‖ ^ 2) ≤
    t ^ 3 / 6 * Rademacher.radE (S.N n) (fun ε =>
      |Rademacher.chaos (S.N n) q ε| ^ 3 *
        Real.exp (t * |Rademacher.chaos (S.N n) q ε|))
  calc
    _ ≤ ∑ k ∈ Finset.range m, Rademacher.radE (S.N n) (fun ε =>
        (t * |Rademacher.chaos (S.N n) q ε|) ^ (k + 3) /
          ((k + 3).factorial : ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      have h := S.norm_sq_hermiteDegreeProjection_le_rademacher_moment β n (k + 3)
      have hmono :
          Rademacher.radE (S.N n) (fun ε => Rademacher.chaos (S.N n) q ε ^ (k + 3)) ≤
            Rademacher.radE (S.N n) (fun ε =>
              |Rademacher.chaos (S.N n) q ε| ^ (k + 3)) := by
        apply Rademacher.radE_mono
        intro ε
        exact (le_abs_self _).trans_eq (abs_pow _ _)
      calc
        _ ≤ (t ^ (k + 3) / (k + 3).factorial) *
            Rademacher.radE (S.N n)
              (fun ε => Rademacher.chaos (S.N n) q ε ^ (k + 3)) := h
        _ ≤ (t ^ (k + 3) / (k + 3).factorial) *
            Rademacher.radE (S.N n)
              (fun ε => |Rademacher.chaos (S.N n) q ε| ^ (k + 3)) := by
            exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = _ := by
            rw [← Rademacher.radE_const_mul]
            congr 1
            funext ε
            rw [mul_pow]
            ring
    _ = Rademacher.radE (S.N n) (fun ε =>
          ∑ k ∈ Finset.range m,
            (t * |Rademacher.chaos (S.N n) q ε|) ^ (k + 3) /
              ((k + 3).factorial : ℝ)) := by
          rw [Rademacher.radE_sum]
    _ ≤ Rademacher.radE (S.N n) (fun ε =>
          t ^ 3 / 6 * (|Rademacher.chaos (S.N n) q ε| ^ 3 *
            Real.exp (t * |Rademacher.chaos (S.N n) q ε|))) := by
          apply Rademacher.radE_mono
          intro ε
          have hb := exp_tail_range_le
            (t * |Rademacher.chaos (S.N n) q ε|)
            (mul_nonneg ht (abs_nonneg _)) m
          convert hb using 1
          ring
    _ = _ := by rw [Rademacher.radE_const_mul]
end Setting
end SYK.CLT
