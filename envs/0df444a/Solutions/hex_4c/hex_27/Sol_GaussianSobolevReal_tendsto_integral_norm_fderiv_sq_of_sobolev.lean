-- Prove2me | solution 1 for GaussianSobolevReal.tendsto_integral_norm_fderiv_sq_of_sobolev
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:18.058067+00:00
-- url     : https://prove2.me/submissions/49c8810d-e7ee-4ded-bb3d-3a3fe0a8a23a

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Theorems.hex_23.hex_01.Thm_GaussianSobolevReal_tendsto_eLpNorm_sq_sub_of_tendsto_L2
import Theorems.hex_42.hex_4f.Thm_GaussianSobolevReal_tendsto_eLpNorm_fderiv_sub_of_sobolev
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}
namespace GaussianSobolevReal
theorem _root_.solution (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x))
    (hg_diff : ∀ k, Differentiable ℝ (g k))
    (hg_grad_cont : ∀ k, Continuous (fun x => fderiv ℝ (g k) x))
    (hf_mem : MemLp (fun x => ‖fderiv ℝ f x‖) 2 μ)
    (hg_mem : ∀ k, MemLp (fun x => ‖fderiv ℝ (g k) x‖) 2 μ)
    (h_tend : Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) μ) atTop (nhds 0)) :
    Tendsto (fun k => ∫ x, ‖fderiv ℝ (g k) x‖^2 ∂μ) atTop
      (nhds (∫ x, ‖fderiv ℝ f x‖^2 ∂μ)) := by
  have h_grad_tend :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
        atTop (nhds 0) :=
    tendsto_eLpNorm_fderiv_sub_of_sobolev f g μ hf_diff hg_diff h_tend
  have h_norm_tend :
      Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) 2 μ)
        atTop (nhds 0) := by
    have h_le : ∀ k,
        eLpNorm (fun x => ‖fderiv ℝ f x‖ - ‖fderiv ℝ (g k) x‖) 2 μ ≤
          eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ := by
      intro k
      refine eLpNorm_mono_ae ?_
      refine Eventually.of_forall ?_
      intro x
      simpa [Real.norm_eq_abs] using
        (abs_norm_sub_norm_le (fderiv ℝ f x) (fderiv ℝ (g k) x))
    refine
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun _ => (0 : ℝ≥0∞))
        (h := fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
        (tendsto_const_nhds) h_grad_tend (by intro k; exact bot_le) h_le
  have hf_cont_norm : Continuous (fun x => ‖fderiv ℝ f x‖) :=
    continuous_norm.comp hf_grad_cont
  have hg_cont_norm : ∀ k, Continuous (fun x => ‖fderiv ℝ (g k) x‖) :=
    fun k => continuous_norm.comp (hg_grad_cont k)
  have h_sq_tend :
      Tendsto
        (fun k =>
          eLpNorm (fun x => (‖fderiv ℝ (g k) x‖)^2 - (‖fderiv ℝ f x‖)^2) (1 : ENNReal) μ)
        atTop (nhds 0) := by
    simpa using
      (tendsto_eLpNorm_sq_sub_of_tendsto_L2
        (f := fun x => ‖fderiv ℝ f x‖) (g := fun k x => ‖fderiv ℝ (g k) x‖) (μ := μ)
        hf_cont_norm hg_cont_norm hf_mem h_norm_tend)
  have h_int_f : Integrable (fun x => ‖fderiv ℝ f x‖^2) μ :=
    hf_mem.integrable_sq
  have h_int_g : ∀ᶠ k in atTop, Integrable (fun x => ‖fderiv ℝ (g k) x‖^2) μ :=
    Eventually.of_forall (fun k => (hg_mem k).integrable_sq)
  have h_int_tend :=
    tendsto_integral_of_L1' (f := fun x => ‖fderiv ℝ f x‖^2)
      h_int_f.aestronglyMeasurable h_int_g h_sq_tend
  simpa using h_int_tend
end GaussianSobolevReal
