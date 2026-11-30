-- Prove2me | solution 1 for CoverDenseAlt.Met.chi_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:44:16.018966+00:00
-- url     : https://prove2.me/submissions/ca08c6dc-e960-4b79-98ab-3b92571a3bd7

import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_ae.hex_60.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_RhoEventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace CoverDenseAlt.Met
theorem _root_.solution (c : (k : K) → J k) {w : (Σ k, J k) → ℂ} (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) :
    ContinuousAt (chi c) w := by
  refine tendsto_finset_prod _ fun k _ => ContinuousAt.div (continuous_apply _).norm.continuousAt
    (continuous_pi fun i => continuous_apply _).norm.continuousAt ?_
  obtain ⟨i, hi⟩ := hw k
  exact norm_ne_zero_iff.2 fun h => hi (congrFun h i)
end CoverDenseAlt.Met
