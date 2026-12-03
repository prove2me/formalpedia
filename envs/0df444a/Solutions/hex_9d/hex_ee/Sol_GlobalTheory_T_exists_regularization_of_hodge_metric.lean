-- Prove2me | solution 1 for GlobalTheory.T.exists_regularization_of_hodge_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:52:30.075203+00:00
-- url     : https://prove2.me/submissions/ec278c06-e00c-460d-9c9c-e63bed94c4f4

import Mathlib
import Definitions.hex_0b.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationOfHodgeMetric
import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsRegularizationOfHodgeMetricStatement
import Theorems.hex_bb.hex_d1.Thm_GlobalTheory_CompanionTheory_Relay_exists_regularization_of_hodge_metric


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (II : IntersectionSystem) (Ψ : Type) [Fintype Ψ] (Ω : Type) [Field Ω] [Algebra ℚ Ω] (W : Ψ → Type) [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)] (D : ComponentData II Ψ K J Ω W) (Hd : HodgeData D) (M : XModel D), ChartPsh D (phMu Hd) → ∃ S : LogLogRegularisationSetting M D.Xo (muLine Hd), S.IsTied := by
  first | exact @GlobalTheory.CompanionTheory.Relay.exists_regularization_of_hodge_metric | exact GlobalTheory.CompanionTheory.Relay.exists_regularization_of_hodge_metric | (intros; apply GlobalTheory.CompanionTheory.Relay.exists_regularization_of_hodge_metric <;> assumption)
end _root_.GlobalTheory.T
