-- Prove2me | solution 1 for LevelTowerAlt.Charts.an_star_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:35.305105+00:00
-- url     : https://prove2.me/submissions/b99687c1-6b8a-47ae-905e-1f9a8981d048

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_eb.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PParametricCircleIntegralAnalytic
import Definitions.hex_98.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviChartRegularityStatementHolds
import Definitions.hex_21.hex_8d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContinuousAtOfHolo
import Theorems.hex_a3.hex_20.Thm_LevelTowerAlt_Charts_an_of_diff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric Set
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open LevelTowerAlt LevelTowerAlt.Charts
namespace LevelTowerAlt.Charts
theorem _root_.solution {σ τ : Type} [Fintype σ] [Fintype τ] {U : Set (σ → ℂ)} {f : (σ → ℂ) → τ → ℂ} (hU : IsOpen U)
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (fun t => star (f (star t))) (star ⁻¹' U) :=
  an_of_diff (hU.preimage continuous_star) fun t ht => by
    have := (hf (star t) ht).differentiableAt.star_star
    rw [star_star] at this
    exact this.differentiableWithinAt
end LevelTowerAlt.Charts
