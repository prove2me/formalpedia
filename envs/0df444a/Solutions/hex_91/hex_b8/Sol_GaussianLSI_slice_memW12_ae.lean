-- Prove2me | solution 1 for GaussianLSI.slice_memW12_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:24.416337+00:00
-- url     : https://prove2.me/submissions/895483f9-499c-44b9-b335-c036086ffd97

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Theorems.hex_5e.hex_98.Thm_GaussianLSI_sliceFunction_differentiable
import Theorems.hex_17.hex_71.Thm_GaussianLSI_deriv_sliceFunction_eq_partialDeriv
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
import Theorems.hex_c8.hex_42.Thm_SubAddEnt_integrable_update_slice
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI
namespace GaussianLSI
theorem _root_.solution {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg : MemW12GaussianPi n g (GaussianMeasure.stdGaussianPi n))
    (hg_diff : Differentiable ℝ g) :
    ∀ᵐ x ∂(GaussianMeasure.stdGaussianPi n),
      GaussianSobolevReal.MemW12GaussianReal (sliceFunction i g x) (gaussianReal 0 1) := by
  have hg_L2 : Integrable (fun z => (g z)^2) (GaussianMeasure.stdGaussianPi n) :=
    (hg.1).integrable_sq
  have hgi_L2 : Integrable (fun z => (partialDeriv i g z)^2) (GaussianMeasure.stdGaussianPi n) :=
    (hg.2 i).integrable_sq
  have h_g_slice :
      ∀ᵐ x ∂(GaussianMeasure.stdGaussianPi n),
        Integrable (fun y => (g (Function.update x i y))^2) (gaussianReal 0 1) := by
    simpa [GaussianMeasure.stdGaussianPi] using
      (SubAddEnt.integrable_update_slice (μs := fun _ : Fin n => gaussianReal 0 1) i
        (fun z => (g z)^2) hg_L2)
  have h_dg_slice :
      ∀ᵐ x ∂(GaussianMeasure.stdGaussianPi n),
        Integrable (fun y => (partialDeriv i g (Function.update x i y))^2) (gaussianReal 0 1) := by
    simpa [GaussianMeasure.stdGaussianPi] using
      (SubAddEnt.integrable_update_slice (μs := fun _ : Fin n => gaussianReal 0 1) i
        (fun z => (partialDeriv i g z)^2) hgi_L2)
  filter_upwards [h_g_slice, h_dg_slice] with x hgx hdx
  have h_slice_cont : Continuous (sliceFunction i g x) :=
    (sliceFunction_differentiable i g hg_diff x).continuous
  have h_slice_aesm : AEStronglyMeasurable (sliceFunction i g x) (gaussianReal 0 1) :=
    h_slice_cont.aestronglyMeasurable
  have h_slice_mem : MemLp (sliceFunction i g x) 2 (gaussianReal 0 1) := by
    refine (MeasureTheory.memLp_two_iff_integrable_sq h_slice_aesm).2 ?_
    simpa [sliceFunction] using hgx
  have h_fderiv_aesm :
      AEStronglyMeasurable (fun y => fderiv ℝ (sliceFunction i g x) y) (gaussianReal 0 1) :=
    (measurable_fderiv (𝕜 := ℝ) (f := sliceFunction i g x)).aestronglyMeasurable
  have h_deriv_sq :
      Integrable (fun y => ‖fderiv ℝ (sliceFunction i g x) y‖^2) (gaussianReal 0 1) := by
    have h_eq : (fun y => ‖fderiv ℝ (sliceFunction i g x) y‖^2) =
        fun y => (partialDeriv i g (Function.update x i y))^2 := by
      funext y
      have h_norm : ‖fderiv ℝ (sliceFunction i g x) y‖ =
          ‖deriv (sliceFunction i g x) y‖ := by
        simpa using
          (norm_deriv_eq_norm_fderiv (f := sliceFunction i g x) (x := y)).symm
      calc
        ‖fderiv ℝ (sliceFunction i g x) y‖^2
            = ‖deriv (sliceFunction i g x) y‖^2 := by
                simp [h_norm]
        _ = (partialDeriv i g (Function.update x i y))^2 := by
            simp [deriv_sliceFunction_eq_partialDeriv (i := i) (g := g) hg_diff x y,
              Real.norm_eq_abs, sq_abs]
    simpa [h_eq] using hdx
  have h_slice_deriv_mem :
      MemLp (fun y => fderiv ℝ (sliceFunction i g x) y) 2 (gaussianReal 0 1) := by
    exact (MeasureTheory.memLp_two_iff_integrable_sq_norm h_fderiv_aesm).2 h_deriv_sq
  exact ⟨h_slice_mem, h_slice_deriv_mem⟩
end GaussianLSI
