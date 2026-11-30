-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_vol_source_ne_zero_c01d417b9dd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:14:28.721452+00:00
-- url     : https://prove2.me/submissions/fce67147-31c6-4bef-945f-231f496b9d19

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_76.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_dens_a13be0d7efd2
import Theorems.hex_c2.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_dens_pos_6d8816055661
import Theorems.hex_4f.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_vol_apply_chart_eb6855749925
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
variable [MeasurableSpace X] [BorelSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) (j : Fin A.n)
    (hne : (A.chart j).source.Nonempty) : vol A ψ (A.chart j).source ≠ 0 := by
  have heq : (A.chart j).target ∩ (A.chart j).symm ⁻¹' (A.chart j).source = (A.chart j).target :=
    inter_eq_left.mpr fun y hy => (A.chart j).map_target hy
  rw [vol_apply_chart A ψ j (A.chart j).open_source.measurableSet subset_rfl, heq]
  intro h0
  rw [lintegral_eq_zero_iff' (((contDiffOn_dens A ψ j).continuousOn.aemeasurable
    (A.chart j).open_target.measurableSet).ennreal_ofReal)] at h0
  obtain ⟨x, hx⟩ := hne
  have hpos : 0 < volume (A.chart j).target :=
    (A.chart j).open_target.measure_pos volume ⟨A.chart j x, (A.chart j).map_source hx⟩
  have hF : ∀ᵐ y ∂(volume.restrict (A.chart j).target), False := by
    filter_upwards [h0, ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy1 hy2
    exact (ENNReal.ofReal_pos.mpr (dens_pos A ψ j hy2)).ne' hy1
  rw [ae_iff] at hF
  simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hF
  exact hpos.ne' hF
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
