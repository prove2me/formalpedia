-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_vol_apply_chart_eb6855749925
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:04:03.892673+00:00
-- url     : https://prove2.me/submissions/3e278e83-ef4a-4929-82a2-328bb45c2cd6

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_70.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_pieceDens_nonneg_a9d754c3ac00
import Theorems.hex_b8.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_contDiffOn_pieceDens_51f6cbc76355
import Theorems.hex_74.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997
import Theorems.hex_90.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_lintegral_piece_33e8a1a8a8a7
import Theorems.hex_68.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_piece_apply_4f4b450ac548

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
theorem _root_.solution (A : FinHolAtlas e X) (ψ : ChartPartition A) (j : Fin A.n) {S : Set X}
    (hS : MeasurableSet S) (hSj : S ⊆ (A.chart j).source) :
    vol A ψ S = ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' S,
      ENNReal.ofReal (dens A ψ j y) := by
  rw [vol, Measure.finsetSum_apply]
  simp_rw [piece_apply A ψ _ hS, lintegral_piece A ψ j _ hS hSj]
  rw [← lintegral_finsetSum']
  · refine setLIntegral_congr_fun (measurableSet_chart_preimage A j hS) fun y _ => ?_
    rw [dens, ENNReal.ofReal_sum_of_nonneg fun i _ => pieceDens_nonneg A ψ j i y]
  · intro i _
    exact (((contDiffOn_pieceDens A ψ j i).continuousOn.mono inter_subset_left).aemeasurable
      (measurableSet_chart_preimage A j hS)).ennreal_ofReal
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
