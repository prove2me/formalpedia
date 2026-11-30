-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseSemipos_proof_55cede00bfff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:51.738022+00:00
-- url     : https://prove2.me/submissions/d58394de-8e11-42f1-a9eb-51895ca377a3

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_4f.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithModel
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Definitions.hex_a5.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseSemipos
import Theorems.hex_b4.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_leviForm_comp_clm_7e8d5d5b231d
import Theorems.hex_00.hex_58.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_contDiffAt_log_fs_a427b8f7d2b8
import Theorems.hex_87.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_scaleL_I_abd09d9b4c6c
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_9e.hex_41.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_leviForm_log_fs_nonneg_4c974b17d733
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_50.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_isSmoothMetric_metric_755bf78ac747
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
open Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace VeroneseSemipos
theorem _root_.solution : VeroneseSemipos.Statement := by
  intro D
  refine ⟨(isSmoothMetric_metric D).mono fun z hz h0 => ?_, fun z hz w _ => ?_⟩
  · obtain ⟨i, hi⟩ := hz ()
    exact hi (congrFun h0 _)
  · have hz0 : z ≠ 0 := by
      intro h0
      obtain ⟨i, hi⟩ := hz.1 ()
      exact hi (congrFun h0 _)
    have e : (fun z => Real.log ((HermLine.ofCone (metric D)).h z)) =
        (fun y => Real.log ((fsMetric (Ix (Idx D))).ρ y)) ∘ scaleL D := rfl
    have hφ : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (fun y => Real.log ((fsMetric (Ix (Idx D))).ρ y)) (scaleL D y) := by
      filter_upwards [isOpen_ne.mem_nhds hz0] with y hy
      exact (contDiffAt_log_fs (scale_ne_zero hy)).differentiableAt (by simp)
    have hφ2 : DifferentiableAt ℝ (fderiv ℝ fun y => Real.log ((fsMetric (Ix (Idx D))).ρ y)) (scaleL D z) :=
      ((contDiffAt_log_fs (scale_ne_zero hz0)).fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt
        one_ne_zero
    rw [e, leviForm_comp_clm _ _ (scaleL_I D) z hφ hφ2 w]
    exact ProjLine.leviForm_log_fs_nonneg (scale_ne_zero hz0) (scaleL D w)
end VeroneseSemipos
end GroundTheory.Heights₂.Heights.HilbertSamuel
