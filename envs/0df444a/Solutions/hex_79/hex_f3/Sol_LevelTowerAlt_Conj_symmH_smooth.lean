-- Prove2me | solution 1 for LevelTowerAlt.Conj.symmH_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:20:07.958028+00:00
-- url     : https://prove2.me/submissions/1e3ad8af-f3af-45cd-8287-c7117121b17d

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_RegMaxReindex
import Definitions.hex_8f.hex_14.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_VerticalFactorSmoothHermitianMetricStatement
import Definitions.hex_b7.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightDominatesEventuallyStatement
import Definitions.hex_37.hex_7e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_TiedSettingSymmetricCharts
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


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
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {A : HermLine J}
    (hA : IsSmoothHerm A) : IsSmoothHerm (symmH A) := by
  unfold IsSmoothHerm at hA ⊢
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (conjVec : ((Σ k, J k) → ℂ) → ((Σ k, J k) → ℂ)) :=
    (starL' ℝ : ((Σ k, J k) → ℂ) ≃L[ℝ] ((Σ k, J k) → ℂ)).contDiff
  have hmaps : Set.MapsTo (conjVec : ((Σ k, J k) → ℂ) → ((Σ k, J k) → ℂ))
      {z : (Σ k, J k) → ℂ | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} {z | ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0} :=
    fun z hz k => (hz k).imp fun i hi => (map_ne_zero _).2 hi
  exact (hA.add (hA.comp hc.contDiffOn hmaps)).div_const 2
end LevelTowerAlt.Conj
