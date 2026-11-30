-- Prove2me | solution 1 for SYK.CLT.Setting.fderiv_Z_self_eq_beta_deriv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:37.905602+00:00
-- url     : https://prove2.me/submissions/58d49260-b264-4929-9fce-5a4ddec8db85

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Theorems.hex_fb.hex_02.Thm_SYK_CLT_Setting_Z_contDiff_couplings
public import Theorems.hex_3c.hex_25.Thm_SYK_CLT_Setting_Z_smul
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
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
namespace SYK.CLT
private theorem Setting.Z_contDiff_beta {q : ℕ} (S : Setting q) (n : ℕ)
    (g : CouplingSpace (S.N n) q) : ContDiff ℝ ⊤ (fun β => S.Z β n g) := by
  have hg : ContDiff ℝ ⊤ (fun b : ℝ => b • g) := contDiff_id.smul contDiff_const
  have h := (S.Z_contDiff_couplings 1 n).comp hg
  simpa only [Function.comp_def, S.Z_smul, mul_one] using h
end SYK.CLT
end
end

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    fderiv ℝ (S.Z β n) g g = β * deriv (fun b => S.Z b n g) β := by
  have hleft := ((S.Z_contDiff_couplings β n).differentiable (by simp)
    ((1 : ℝ) • g)).hasFDerivAt.comp_hasDerivAt 1 ((hasDerivAt_id (1 : ℝ)).smul_const g)
  have hright := ((S.Z_contDiff_beta n g).differentiable (by simp) (1 * β)).hasDerivAt.comp 1
    ((hasDerivAt_id (1 : ℝ)).mul_const β)
  simp only [one_smul, Function.comp_def] at hleft
  simp only [one_mul, Function.comp_def] at hright
  simp_rw [S.Z_smul] at hleft
  have h := hleft.unique hright
  simpa only [mul_comm] using h
end Setting
end SYK.CLT
