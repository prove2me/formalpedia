-- Prove2me | solution 1 for GaussianSobolevReal.hasCompactSupport_phi_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:50:47.295854+00:00
-- url     : https://prove2.me/submissions/35903fc1-0915-4a84-97b3-aa9c006326b8

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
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
theorem _root_.solution {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => phi ((g x)^2)) := by
  classical
  rw [hasCompactSupport_def] at hg ⊢
  have h_support : Function.support (fun x => phi ((g x)^2)) ⊆ Function.support g := by
    intro x hx
    by_contra hxg
    have hgx : g x = 0 := by
      by_contra hne
      exact hxg (by simp [Function.mem_support, hne])
    have hphi : phi ((g x)^2) = 0 := by
      simp [phi, hgx]
    exact hx (by simp [hphi])
  refine (hg.of_isClosed_subset isClosed_closure ?_)
  exact closure_mono h_support
end GaussianSobolevReal
