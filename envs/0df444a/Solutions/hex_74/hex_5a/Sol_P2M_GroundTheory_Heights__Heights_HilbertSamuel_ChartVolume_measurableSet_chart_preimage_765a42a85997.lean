-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartVolume_measurableSet_chart_preimage_765a42a85997
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:21:53.324626+00:00
-- url     : https://prove2.me/submissions/b5038883-68ec-4a98-adb3-d1bd797b9ee4

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_8a.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PChartPartitionExists
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_47.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmoothChartVolume
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
theorem _root_.solution (A : FinHolAtlas e X) (j : Fin A.n) {S : Set X}
    (hS : MeasurableSet S) : MeasurableSet ((A.chart j).target ∩ (A.chart j).symm ⁻¹' S) := by
  have hc : Continuous ((A.chart j).target.restrict (A.chart j).symm) :=
    (A.chart j).continuousOn_symm.restrict
  have h := MeasurableSet.subtype_image (A.chart j).open_target.measurableSet (hc.measurable hS)
  convert h using 1
  ext y
  constructor
  · rintro ⟨hy, hyS⟩
    exact ⟨⟨y, hy⟩, hyS, rfl⟩
  · rintro ⟨⟨y, hy⟩, hyS, rfl⟩
    exact ⟨hy, hyS⟩
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartVolume
