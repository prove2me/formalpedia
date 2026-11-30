-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_pieceDens_51f6cbc76355
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:35:55.376811+00:00
-- url     : https://prove2.me/submissions/8b9dedd1-58a9-4fc6-bccc-7e77fdfbcc97

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_c3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_isOpen_overlap_7c06cbc3d7d7
import Theorems.hex_17.hex_36.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_jac_daf3fee07802
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) (j i : Fin A.n) :
    ContDiffOn ℝ ∞ (pieceDens A ψ j i) (A.chart j).target := by
  intro y hy
  refine ContDiffAt.contDiffWithinAt ?_
  have hψ : ContDiffOn ℝ ∞ (fun y => ψ.χ i ((A.chart j).symm y)) (A.chart j).target := by
    have h := ψ.smooth i j
    simpa [FinHolAtlas.Smooth, FinHolAtlas.SmoothOn, Function.comp_def] using h
  by_cases hyo : y ∈ overlap A j i
  · have hev : pieceDens A ψ j i =ᶠ[𝓝 y] fun y => ψ.χ i ((A.chart j).symm y) * jac A j i y := by
      filter_upwards [(isOpen_overlap A j i).mem_nhds hyo] with w hw
      simp [pieceDens, indicator_of_mem hw]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    exact ((hψ.mono inter_subset_left).mul (contDiffOn_jac A j i)).contDiffAt
      ((isOpen_overlap A j i).mem_nhds hyo)
  · have hns : (A.chart j).symm y ∉ tsupport (ψ.χ i) := fun h => hyo ⟨hy, ψ.tsupport_subset i h⟩
    have hW : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (tsupport (ψ.χ i))ᶜ) :=
      (A.chart j).continuousOn_symm.isOpen_inter_preimage (A.chart j).open_target
        (isClosed_tsupport _).isOpen_compl
    have hev : pieceDens A ψ j i =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hW.mem_nhds ⟨hy, hns⟩] with w hw
      by_cases hwo : w ∈ overlap A j i
      · simp [pieceDens, indicator_of_mem hwo, image_eq_zero_of_notMem_tsupport hw.2]
      · simp [pieceDens, indicator_of_notMem hwo]
    exact contDiffAt_const.congr_of_eventuallyEq hev
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
