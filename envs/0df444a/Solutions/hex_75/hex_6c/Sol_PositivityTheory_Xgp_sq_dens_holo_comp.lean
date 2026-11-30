-- Prove2me | solution 1 for PositivityTheory.Xgp.sq_dens.holo_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:10:09.72417+00:00
-- url     : https://prove2.me/submissions/e25833f6-0528-4be4-bfa3-ebc56c8f463a

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
import Theorems.hex_7e.hex_65.Thm_PositivityTheory_Xgp_sq_dens_PH_symm
import Theorems.hex_5b.hex_85.Thm_PositivityTheory_Xgp_sq_dens_PH_comp
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
namespace PositivityTheory.Xgp.sq_dens
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {V : Set X} {G : X → ℂ}
    (hG : A.HoloOn V G) {Vp : Set (Fin e → ℂ)} {Φ : (Fin e → ℂ) → X} (hΦ : IsParam A Vp Φ) {z : Fin e → ℂ}
    (hz : z ∈ Vp) (hzV : Φ z ∈ V) : AnalyticAt ℂ (fun w => G (Φ w)) z := by
  obtain ⟨j, hj⟩ := A.cover (Φ z)
  have hcont : ContinuousAt Φ z := hΦ.2.1.continuousAt (hΦ.1.mem_nhds hz)
  have h1 : AnalyticAt ℂ (A.chart j ∘ Φ) z := hΦ.2.2.2 j z ⟨hz, hj⟩
  have h2 : AnalyticAt ℂ (G ∘ (A.chart j).symm) ((A.chart j ∘ Φ) z) :=
    hG j _ ⟨(A.chart j).map_source hj, by simp [(A.chart j).left_inv hj, hzV]⟩
  refine (h2.comp h1).congr ?_
  filter_upwards [hcont.preimage_mem_nhds ((A.chart j).open_source.mem_nhds hj)] with w hw
  simp [Function.comp, (A.chart j).left_inv hw]
end PositivityTheory.Xgp.sq_dens
