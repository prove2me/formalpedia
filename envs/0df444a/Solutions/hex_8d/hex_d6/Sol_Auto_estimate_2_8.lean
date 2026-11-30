-- Prove2me | solution 1 for Auto.estimate_2_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:13:08.054135+00:00
-- url     : https://prove2.me/submissions/ffc8a778-bddb-4b7c-a893-305135f12e97

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_c4.hex_bd.Thm_Auto_hilbertKernelL1_nonneg
public import Theorems.hex_ab.hex_45.Thm_Auto_sq_rowSum_le
public import Theorems.hex_44.hex_a1.Thm_Auto_integrable_sum_sq_rowSum
public import Theorems.hex_75.hex_9f.Thm_Auto_integral_sq_bigV_le
public import Theorems.hex_a2.hex_78.Thm_Auto_nrm4_nonneg
public import Theorems.hex_c7.hex_d2.Thm_Auto_memLp_phaseCombination
public import Theorems.hex_cf.hex_b8.Thm_Auto_bestConst_nonneg
public import Theorems.hex_1e.hex_a5.Thm_Auto_nrm4_phaseSum_le
public import Theorems.hex_ca.hex_00.Thm_Auto_integral_sqFun_sq_mul_le
public import Theorems.hex_11.hex_d3.Thm_Auto_interchange
public import Theorems.hex_ba.hex_e0.Thm_Auto_sum_normSq_mul_normSq_signedSum_le
public import Theorems.hex_94.hex_38.Thm_Auto_integrable_normSq_mul_normSq_signedSum
public import Theorems.hex_4a.hex_67.Thm_Auto_integrable_sqFun_sq_mul_kernelAvg
public import Theorems.hex_c4.hex_02.Thm_Auto_continuous_kernel_mul_spaceIntegral

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) :
    ∫ x, bigV f x ^ 2 ∂μ
      ≤ 4 * (hilbertKernelL1 N ^ 2 * (bestConst μ f ^ 2 * nrmS μ f ^ 2)) := by
  have hA : 0 ≤ hilbertKernelL1 N := hilbertKernelL1_nonneg N
  have hRow := integrable_sum_sq_rowSum hf.memLp
  have hWsum : Integrable (fun x ↦ ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2) μ :=
    integrable_finsetSum _ fun m _ ↦ integrable_normSq_mul_normSq_signedSum hf.memLp m
  have hAvg := integrable_sqFun_sq_mul_kernelAvg hf.memLp
  -- (2.6) and the pointwise bound on the row sums
  have step1 : (∫ x, ∑ m, rowSum f m x ^ 2 ∂μ)
      ≤ ∫ x, ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2 ∂μ :=
    integral_mono hRow hWsum fun x ↦
      Finset.sum_le_sum fun m _ ↦ sq_rowSum_le f m x
  -- the kernel representation and weighted Cauchy-Schwarz
  have step2 : (∫ x, ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2 ∂μ)
      ≤ hilbertKernelL1 N * ∫ x, sqFun f x ^ 2 *
          (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) ∂μ := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_mono hWsum (hAvg.const_mul _) fun x ↦
      sum_normSq_mul_normSq_signedSum_le f x
  -- the interchange and Hölder
  have step3 : (∫ x, sqFun f x ^ 2 *
        (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) ∂μ)
      ≤ hilbertKernelL1 N * (bestConst μ f ^ 2 * nrmS μ f ^ 2) := by
    rw [interchange hf.memLp]
    have hbound : ∀ θ ∈ Set.Icc (0:ℝ) 1,
        |hilbertKernel N θ| * (∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ)
          ≤ |hilbertKernel N θ| * (nrmS μ f ^ 2 * bestConst μ f ^ 2) := by
      intro θ _
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (integral_sqFun_sq_mul_le hf.memLp
        (memLp_phaseCombination hf.memLp fun n ↦ eZ (n : ℤ) θ)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h := nrm4_phaseSum_le hf.memLp θ
      have h0 := nrm4_nonneg μ (phaseSum f θ)
      exact pow_le_pow_left₀ h0 h 2
    have hi1 : IntervalIntegrable (fun θ : ℝ ↦ |hilbertKernel N θ| *
        ∫ x, sqFun f x ^ 2 * ‖phaseSum f θ x‖ ^ 2 ∂μ) volume 0 1 :=
      (continuous_kernel_mul_spaceIntegral hf.memLp).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ ↦ |hilbertKernel N θ| *
        (nrmS μ f ^ 2 * bestConst μ f ^ 2)) volume 0 1 :=
      (((continuous_hilbertKernel N).abs).mul continuous_const).intervalIntegrable _ _
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi1 hi2 hbound
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, ← hilbertKernelL1]
    ring
  have hMnn : 0 ≤ bestConst μ f := bestConst_nonneg hf.memLp
  calc ∫ x, bigV f x ^ 2 ∂μ
      ≤ 4 * ∫ x, ∑ m, rowSum f m x ^ 2 ∂μ := integral_sq_bigV_le hf
    _ ≤ 4 * ∫ x, ∑ m, ‖f m x‖ ^ 2 * ‖signedSum f m x‖ ^ 2 ∂μ := by linarith
    _ ≤ 4 * (hilbertKernelL1 N * ∫ x, sqFun f x ^ 2 *
          (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2) ∂μ) := by linarith
    _ ≤ 4 * (hilbertKernelL1 N * (hilbertKernelL1 N *
          (bestConst μ f ^ 2 * nrmS μ f ^ 2))) := by
        have := mul_le_mul_of_nonneg_left step3 hA
        linarith
    _ = 4 * (hilbertKernelL1 N ^ 2 * (bestConst μ f ^ 2 * nrmS μ f ^ 2)) := by ring
end Auto
