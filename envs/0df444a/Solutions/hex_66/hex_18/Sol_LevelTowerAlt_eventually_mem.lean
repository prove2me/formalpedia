-- Prove2me | solution 1 for LevelTowerAlt.eventually_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:50:22.201495+00:00
-- url     : https://prove2.me/submissions/df3d1b18-ffa0-4d85-90f8-40423ead8671

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_89.hex_a2.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtSmoothOnProj
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e8.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedRegularizationAsymptotic
import Theorems.hex_f4.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Regular_contDiffAt_comp_symm_of_smoothOn_ea30a6a65011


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
open LevelTowerAlt
open GroundTheory.Heights₂.Heights.Regular (PotentialCharts contDiffAt_comp_symm_of_smoothOn)
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ]
  {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : Ψ → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  (D : ComponentData II Ψ K J Ω W) (M : XModel D)
namespace LevelTowerAlt
theorem _root_.solution (a : Fin D.nCharts) {t : Fin D.n → ℂ} (ht : t ∈ Metric.ball (0 : Fin D.n → ℂ) 1) :
    ∀ᶠ s : Fin D.n → ℂ in 𝓝 t, (D.chart a).γ s ∈ mcPts (mCoordIdeal D.y) := by
  filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs using (D.chart a).mem s hs
end LevelTowerAlt
