-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_lintegral_piece_33e8a1a8a8a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:54:39.726956+00:00
-- url     : https://prove2.me/submissions/c8fb9659-2b79-4041-a5ab-1607a6375fcc

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_c3.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_isOpen_overlap_7c06cbc3d7d7
import Theorems.hex_62.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_analyticOnNhd_trans_09c29e27a2df
import Theorems.hex_ea.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_image_trans_bbefdefbe819
import Theorems.hex_db.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_injOn_trans_8bd39c1ae247
import Theorems.hex_74.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_fc.hex_7b.Thm_ReciprocityTheory_AnForm_A_lintegral_image_eq_lintegral_normSq_det_mul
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
variable [MeasurableSpace X] [BorelSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) (j i : Fin A.n) {S : Set X}
    (hS : MeasurableSet S) (hSj : S ⊆ (A.chart j).source) :
    ∫⁻ z in (A.chart i).target ∩ (A.chart i).symm ⁻¹' S, ENNReal.ofReal (ψ.χ i ((A.chart i).symm z)) =
      ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' S, ENNReal.ofReal (pieceDens A ψ j i y) := by
  set B := (A.chart i).target ∩ (A.chart i).symm ⁻¹' S with hBdef
  set C := (A.chart j).target ∩ (A.chart j).symm ⁻¹' S with hCdef
  have hB : MeasurableSet B := measurableSet_chart_preimage A i hS
  have hC : MeasurableSet C := measurableSet_chart_preimage A j hS
  set G : (Fin e → ℂ) → ENNReal := B.indicator fun z => ENNReal.ofReal (ψ.χ i ((A.chart i).symm z))
    with hGdef
  set H : (Fin e → ℂ) → ENNReal := C.indicator fun y => ENNReal.ofReal (pieceDens A ψ j i y)
    with hHdef
  have hGs : Function.support G ⊆ overlap A i j := by
    intro z hz
    have hzB : z ∈ B := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    exact ⟨hzB.1, hSj hzB.2⟩
  have hHs : Function.support H ⊆ overlap A j i := by
    intro y hy
    by_contra h
    apply hy
    by_cases hyC : y ∈ C
    · simp [H, indicator_of_mem hyC, pieceDens, indicator_of_notMem h]
    · exact indicator_of_notMem hyC _
  rw [← lintegral_indicator hB, ← lintegral_indicator hC, ← hGdef, ← hHdef,
    ← setLIntegral_eq_of_support_subset hGs, ← setLIntegral_eq_of_support_subset hHs,
    ← image_trans A j i, lintegral_image_eq_lintegral_normSq_det_mul _ _ (isOpen_overlap A j i)
      (analyticOnNhd_trans A j i) (injOn_trans A j i)]
  refine setLIntegral_congr_fun (isOpen_overlap A j i).measurableSet fun y hy => ?_
  have hsym : (A.chart i).symm (trans A j i y) = (A.chart j).symm y := (A.chart i).left_inv hy.2
  have htar : trans A j i y ∈ (A.chart i).target := (A.chart i).map_source hy.2
  by_cases hyS : (A.chart j).symm y ∈ S
  · have hB' : trans A j i y ∈ B := ⟨htar, by rw [Set.mem_preimage, hsym]; exact hyS⟩
    have hC' : y ∈ C := ⟨hy.1, hyS⟩
    simp only [G, H, indicator_of_mem hB', indicator_of_mem hC', hsym, pieceDens,
      indicator_of_mem hy, jac]
    rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    congr 1
    ring
  · have hB' : trans A j i y ∉ B := fun h => hyS (by
      have h2 := h.2
      rwa [Set.mem_preimage, hsym] at h2)
    have hC' : y ∉ C := fun h => hyS h.2
    simp [G, H, indicator_of_notMem hB', indicator_of_notMem hC']
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
