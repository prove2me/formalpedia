-- Prove2me | solution 1 for GaussianSobolevReal.integrable_phi_sq_of_compactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:51:24.827752+00:00
-- url     : https://prove2.me/submissions/cb8db3bc-3bbc-429f-9bc6-6d83faa1a129

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Theorems.hex_78.hex_a1.Thm_GaussianSobolevReal_phi_continuous
import Theorems.hex_46.hex_cf.Thm_GaussianSobolevReal_hasCompactSupport_phi_sq
import Theorems.hex_31.hex_b0.Thm_contDiff_charFun
import Theorems.hex_de.hex_ea.Thm_continuous_charFun
attribute [local fun_prop] contDiff_charFun
attribute [local fun_prop] continuous_charFun



set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}
namespace GaussianSobolevReal
theorem _root_.solution {g : ℝ → ℝ} (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ]
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x => phi ((g x)^2)) μ := by
  have h_cont : Continuous (fun x => phi ((g x)^2)) := by
    have h_sq : Continuous (fun x => (g x)^2) := by
      fun_prop
    exact phi_continuous.comp h_sq
  have h_supp : HasCompactSupport (fun x => phi ((g x)^2)) :=
    hasCompactSupport_phi_sq hg_supp
  exact h_cont.integrable_of_hasCompactSupport h_supp
end GaussianSobolevReal
