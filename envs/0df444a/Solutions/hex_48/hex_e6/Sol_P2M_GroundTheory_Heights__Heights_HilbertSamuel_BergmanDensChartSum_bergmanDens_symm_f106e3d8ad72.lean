-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_bergmanDens_symm_f106e3d8ad72
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:41.261342+00:00
-- url     : https://prove2.me/submissions/6925f82c-0c05-4676-bc59-fbc396270390

import Mathlib
import Definitions.hex_9f.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBergmanDensChartSum
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_c9.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBergmanDensChartSum
import Theorems.hex_7b.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BergmanDensChartSum_densIn_eq_19a05acb1aac

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.A
open scoped ENNReal ContDiff ComplexConjugate Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
variable [MeasurableSpace X] [BorelSpace X]
variable {L : HolLineBundle A}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
theorem _root_.solution (W : Weight L) (dV : SmoothVolume A) (j : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ (A.chart j).target) :
    bergmanDens W dV ((A.chart j).symm y) =
      chernTopDens W j y / ((D.factorial : ℝ) * dV.dens j y) := by
  have hx : (A.chart j).symm y ∈ (A.chart j).source := (A.chart j).map_target hy
  show densIn W dV (chartIdx A ((A.chart j).symm y)) ((A.chart j).symm y) = _
  have h : densIn W dV (chartIdx A ((A.chart j).symm y)) ((A.chart j).symm y) =
      densIn W dV j ((A.chart j).symm y) :=
    densIn_eq W dV _ j ⟨Classical.choose_spec (A.cover _), hx⟩
  rw [h, densIn, (A.chart j).right_inv hy]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BergmanDensChartSum
