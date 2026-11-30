-- Prove2me | solution 1 for GaussianLSI.slice_fderiv_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:52:33.607127+00:00
-- url     : https://prove2.me/submissions/ef2ed4a9-8f72-4114-8614-4024d376554c

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Theorems.hex_17.hex_71.Thm_GaussianLSI_deriv_sliceFunction_eq_partialDeriv
import Theorems.hex_ef.hex_67.Thm_GaussianLSI_continuous_fderiv_of_continuous_deriv
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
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
    (hg_diff : Differentiable ℝ g)
    (hg_grad_cont : ∀ i, Continuous (fun x => partialDeriv i g x))
    (x : Fin n → ℝ) :
    Continuous (fun y => fderiv ℝ (sliceFunction i g x) y) := by
  have h_update_cont : Continuous (fun y => Function.update x i y) := by
    simpa using (Continuous.update (f := fun _ : ℝ => x) (g := fun y : ℝ => y)
      (i := i) continuous_const continuous_id)
  have h_deriv_cont : Continuous (fun y => deriv (sliceFunction i g x) y) := by
    have h_eq : (fun y => deriv (sliceFunction i g x) y) =
        fun y => partialDeriv i g (Function.update x i y) := by
      funext y
      exact deriv_sliceFunction_eq_partialDeriv i g hg_diff x y
    simpa [h_eq, Function.comp_def] using (hg_grad_cont i).comp h_update_cont
  exact continuous_fderiv_of_continuous_deriv (f := sliceFunction i g x) h_deriv_cont
end GaussianLSI
