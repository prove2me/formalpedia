-- Prove2me | solution 1 for Auto.page9_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:28:11.187713+00:00
-- url     : https://prove2.me/submissions/3f012c8d-a124-4986-b957-8e24f5703a58

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_c4.hex_bd.Thm_Auto_hilbertKernelL1_nonneg
public import Theorems.hex_ad.hex_ff.Thm_Auto_integrable_sq_bigV
public import Theorems.hex_4f.hex_bd.Thm_Auto_nrmS_nonneg
public import Theorems.hex_cf.hex_b8.Thm_Auto_bestConst_nonneg
public import Theorems.hex_1a.hex_2d.Thm_Auto_sq_integral_mul_le
public import Theorems.hex_13.hex_50.Thm_Auto_integrable_bigH_mul_bigVphase
public import Theorems.hex_24.hex_cd.Thm_Auto_page9_swap
public import Theorems.hex_16.hex_5a.Thm_Auto_orderedSuperorthogonal_phaseFamily
public import Theorems.hex_94.hex_c1.Thm_Auto_integral_sq_bigVphase_le
public import Theorems.hex_dc.hex_10.Thm_Auto_nrm2_nonneg
public import Theorems.hex_c8.hex_6d.Thm_Auto_nrm2_sq
public import Theorems.hex_66.hex_f5.Thm_Auto_nrm2_le_of_sq_le
public import Theorems.hex_4a.hex_60.Thm_Auto_integrable_sq_bigH
public import Theorems.hex_db.hex_37.Thm_Auto_continuous_kernel_mul_pairing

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
    nrm2 μ (bigH f)
      ≤ hilbertKernelL1 N * (2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f) := by
  set P := nrm2 μ (bigH f) with hP
  set B := 2 * hilbertKernelL1 N * bestConst μ f * nrmS μ f with hB
  have hA : 0 ≤ hilbertKernelL1 N := hilbertKernelL1_nonneg N
  have hBnn : 0 ≤ B := by
    rw [hB]
    have := bestConst_nonneg hf.memLp
    have := nrmS_nonneg μ f
    positivity
  have hPnn : 0 ≤ P := nrm2_nonneg _ _
  -- the uniform bound on `‖V(θ)‖_2`
  have hV : ∀ θ : ℝ, nrm2 μ (bigVphase f θ) ≤ B := by
    intro θ
    refine nrm2_le_of_sq_le hBnn ?_
    have h := integral_sq_bigVphase_le hf θ
    calc (∫ x, bigVphase f θ x ^ 2 ∂μ)
        ≤ 4 * (hilbertKernelL1 N ^ 2 * (bestConst μ f ^ 2 * nrmS μ f ^ 2)) := h
      _ = B ^ 2 := by rw [hB]; ring
  -- Cauchy-Schwarz in `x`
  have hJ : ∀ θ : ℝ, |∫ x, bigH f x * bigVphase f θ x ∂μ| ≤ P * B := by
    intro θ
    have hGsq : Integrable (fun x ↦ bigVphase f θ x ^ 2) μ :=
      integrable_sq_bigV (orderedSuperorthogonal_phaseFamily hf θ).memLp
    have hCS := sq_integral_mul_le (integrable_sq_bigH hf.memLp) hGsq
      (integrable_bigH_mul_bigVphase hf.memLp θ)
    rw [← nrm2_sq μ (bigH f), ← nrm2_sq μ (bigVphase f θ)] at hCS
    have hstep : (∫ x, bigH f x * bigVphase f θ x ∂μ) ^ 2 ≤ (P * B) ^ 2 := by
      refine hCS.trans ?_
      have h1 := hV θ
      have h2 := nrm2_nonneg μ (bigVphase f θ)
      calc P ^ 2 * nrm2 μ (bigVphase f θ) ^ 2
          ≤ P ^ 2 * B ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ h2 h1 2
        _ = (P * B) ^ 2 := by ring
    have h3 := Real.sqrt_le_sqrt hstep
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h3
  -- pair `H` against itself through the kernel
  have hi1 : IntervalIntegrable (fun θ : ℝ ↦ hilbertKernel N θ *
      ∫ x, bigH f x * bigVphase f θ x ∂μ) volume 0 1 :=
    (continuous_kernel_mul_pairing hf.memLp).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ ↦ |hilbertKernel N θ| * (P * B)) volume 0 1 :=
    (((continuous_hilbertKernel N).abs).mul continuous_const).intervalIntegrable _ _
  have hchain : (∫ x, bigH f x ^ 2 ∂μ) ≤ hilbertKernelL1 N * (P * B) := by
    rw [page9_swap hf.memLp]
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hi1 hi2
      (fun θ _ ↦ by
        calc hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ
            ≤ |hilbertKernel N θ * ∫ x, bigH f x * bigVphase f θ x ∂μ| := le_abs_self _
          _ = |hilbertKernel N θ| * |∫ x, bigH f x * bigVphase f θ x ∂μ| := abs_mul _ _
          _ ≤ |hilbertKernel N θ| * (P * B) := by
              exact mul_le_mul_of_nonneg_left (hJ θ) (abs_nonneg _))
    refine hmono.trans_eq ?_
    rw [intervalIntegral.integral_mul_const, ← hilbertKernelL1]
  -- conclude `P^2 ≤ A_N P B`, hence `P ≤ A_N B`
  rw [← nrm2_sq μ (bigH f)] at hchain
  rcases eq_or_lt_of_le hPnn with hp | hp
  · rw [← hp]
    positivity
  · nlinarith [hchain, hp]
end Auto
