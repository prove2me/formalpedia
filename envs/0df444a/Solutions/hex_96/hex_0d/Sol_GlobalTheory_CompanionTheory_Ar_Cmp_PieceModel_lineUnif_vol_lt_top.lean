-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel.lineUnif_vol_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:34:09.348047+00:00
-- url     : https://prove2.me/submissions/17a22717-85f9-495b-852c-567ba6088316

import Mathlib
import Definitions.hex_f8.hex_03.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_SimilitudeFactorFormGroupBoundedOfTestSupport
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Definitions.hex_af.hex_1b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GramSignatureTwoOneEntryZeroZero
import Definitions.hex_74.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEmptyZeroPieces
import Theorems.hex_36.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_PieceModel_lineUnif_vol
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open GlobalTheory.CompanionTheory.Ar.PB.LineModel
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
theorem _root_.solution : lineUnif.vol 0 < ⊤ := by
  rw [lineUnif_vol]
  have h := (volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp
    (f := fun w : ℂ => ENNReal.ofReal (((1 + ‖w‖ ^ 2) ^ 2)⁻¹)) (by fun_prop)
  have h2 : Integrable (fun w : ℂ => (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp; norm_num)
  have h3 : (fun w : ℂ => (1 + ‖w‖ ^ 2) ^ (-(4 : ℝ) / 2)) = fun w : ℂ => ((1 + ‖w‖ ^ 2) ^ 2)⁻¹ := by
    funext w
    rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [h3] at h2
  exact lt_of_eq_of_lt h h2.lintegral_lt_top
end GlobalTheory.CompanionTheory.Ar.Cmp.PieceModel
