-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.LineModel.chart_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:19:33.609881+00:00
-- url     : https://prove2.me/submissions/fe2a5959-cdc1-439c-8d3c-d858bccc2bc7

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
import Theorems.hex_d4.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_one
import Theorems.hex_c6.hex_19.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_head_two
import Theorems.hex_80.hex_d9.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_gram_frame_zero
import Theorems.hex_8a.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_frame
import Theorems.hex_ab.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_det_gram_frame
import Theorems.hex_8a.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_LineModel_holo_frame
import Theorems.hex_28.hex_35.Thm_ReciprocityTheory_AnForm_M_holoOn_const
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
theorem _root_.solution {x : OnePoint ℂ} (hx : x ∈ disc) : IsPeriodChart p1 1 discPot x disc frame := by
  refine ⟨OnePoint.isOpen_image_coe.2 Metric.isOpen_ball, hx, holo_frame (Set.image_subset_range _ _),
    fun τ y hy => ⟨?_, ?_⟩, ?_⟩
  · rw [det_frame]; exact isUnit_one
  · obtain ⟨z, hz, rfl⟩ := hy
    have hz' : ‖z‖ < 1 := by simpa using hz
    have hp : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    show (-gramHead (sigForm 2 1) 1 (frame () (z : OnePoint ℂ))).PosDef
    have e : -gramHead (sigForm 2 1) 1 (frame () (z : OnePoint ℂ)) =
        Matrix.diagonal fun _ => ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      ext a b
      obtain rfl : a = default := Subsingleton.elim _ _
      obtain rfl : b = default := Subsingleton.elim _ _
      show -gramOf (sigForm 2 1) (frame () (z : OnePoint ℂ)) 0 0 = _
      rw [gram_frame_zero]
      simp [sigForm, neg_add_eq_sub]
    rw [e, Matrix.posDef_diagonal_iff]
    intro _
    exact_mod_cast hp
  · rintro ⟨⟨⟩, i⟩
    refine ⟨fun _ => 0, holoOn_const _ 0, fun y _ => ?_⟩
    fin_cases i
    · show -(1 / 2) * Real.log (1 - ‖crd0 y‖ ^ 2) =
        gramLog (sigForm 2 1) 2 (frame () y) - gramLog (sigForm 2 1) 1 (frame () y) + 0
      rw [gramLog, gramLog, det_head_two, det_head_one, gram_frame_zero, det_gram_frame, Complex.norm_real,
        Real.norm_eq_abs, Real.log_abs, ← Real.log_neg_eq_log (1 - _)]
      simp [sigForm, neg_add_eq_sub]
    · show (0 : ℝ) = gramLog (sigForm 2 1) 2 (frame () y) - gramLog (sigForm 2 1) 1 (frame () y) +
        gramLog (sigForm 2 1) 1 (frame () y) + 0
      rw [gramLog, det_head_two, det_gram_frame]
      simp [sigForm]
end GlobalTheory.CompanionTheory.Ar.PB.LineModel
