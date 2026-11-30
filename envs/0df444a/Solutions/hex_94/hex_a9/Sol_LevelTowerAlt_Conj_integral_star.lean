-- Prove2me | solution 1 for LevelTowerAlt.Conj.integral_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:19:59.290872+00:00
-- url     : https://prove2.me/submissions/20f98578-076f-45de-9ceb-d122827f378f

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_37.hex_7e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedSettingSymmetricCharts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt LevelTowerAlt.Conj
open MeasureTheory Metric
open ReciprocityTheory.AnForm.A (Mollifier molli regMax)
open GroundTheory.Heights₂.Heights.Regular
namespace LevelTowerAlt.Conj
theorem _root_.solution {n : ℕ} (g : (Fin n → ℂ) → ℝ) : ∫ v, g (star v) = ∫ v, g v := by
  have hc : MeasurePreserving (fun z : ℂ => star z) volume volume := Complex.conjLIE.measurePreserving
  have hmp : MeasurePreserving (fun v : Fin n → ℂ => star v) volume volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ => volume) (fun _ => volume) (fun _ => hc)
  exact hmp.integral_comp (starL' ℝ : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ)).toHomeomorph.measurableEmbedding g
end LevelTowerAlt.Conj
