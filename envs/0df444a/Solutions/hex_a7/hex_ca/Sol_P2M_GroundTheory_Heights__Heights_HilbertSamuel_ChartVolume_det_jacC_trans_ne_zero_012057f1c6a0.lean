-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_det_jacC_trans_ne_zero_012057f1c6a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:16:10.612249+00:00
-- url     : https://prove2.me/submissions/4c0ea360-bbf2-452b-a3e6-490e683fd7c3

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_c3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_isOpen_overlap_7c06cbc3d7d7
import Theorems.hex_62.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_trans_09c29e27a2df
import Theorems.hex_ea.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_image_trans_bbefdefbe819
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_41.hex_70.Thm_ReciprocityTheory_AnForm_A_det_jacC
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (j i : Fin A.n) {y : Fin e → ℂ}
    (hy : y ∈ overlap A j i) : (jacC (trans A j i) y).det ≠ 0 := by
  rw [det_jacC]
  have hyi : trans A j i y ∈ overlap A i j := image_trans A j i ▸ mem_image_of_mem _ hy
  have h1 : DifferentiableAt ℂ (trans A j i) y := (analyticOnNhd_trans A j i y hy).differentiableAt
  have h2 : DifferentiableAt ℂ (trans A i j) (trans A j i y) :=
    (analyticOnNhd_trans A i j _ hyi).differentiableAt
  have hid : trans A i j ∘ trans A j i =ᶠ[𝓝 y] id := by
    filter_upwards [(isOpen_overlap A j i).mem_nhds hy] with w hw
    show A.chart j ((A.chart i).symm (A.chart i ((A.chart j).symm w))) = w
    rw [(A.chart i).left_inv hw.2, (A.chart j).right_inv hw.1]
  have hc := fderiv_comp y h2 h1
  rw [hid.fderiv_eq, fderiv_id] at hc
  have hlin : ((fderiv ℂ (trans A i j) (trans A j i y) : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ)).comp
      (fderiv ℂ (trans A j i) y : (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have hv := congrArg (fun L : (Fin e → ℂ) →L[ℂ] (Fin e → ℂ) => L v) hc
    simpa using hv.symm
  have h := congrArg LinearMap.det hlin
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  exact right_ne_zero_of_mul_eq_one h
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
