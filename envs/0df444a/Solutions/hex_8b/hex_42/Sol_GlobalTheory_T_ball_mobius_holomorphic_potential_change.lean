-- Prove2me | solution 1 for GlobalTheory.T.ball_mobius_holomorphic_potential_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:43:27.838986+00:00
-- url     : https://prove2.me/submissions/7bd7d159-b858-4847-a946-a4dd98cfd8e7

import Mathlib
import Definitions.hex_20.hex_73.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChange
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_46.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallMobiusHolomorphicPotentialChangeStatement
import Theorems.hex_f8.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_Moeb_moebBall_props


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Automorphic GlobalTheory.CompanionTheory.Ar.Cusp.Dict
open scoped ENNReal InnerProductSpace
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] (j j' n : ℕ) (q : Ψ × Fin j × Fin j' ≃ Fin n) (u : Ψ → Matrix (Sg j j') (Sg j j') ℂ), (∀ τ, IsSgU (u τ)) → DifferentiableOn ℂ (moebBall q u) (ballDom q) ∧ Set.MapsTo (moebBall q u) (ballDom q) (ballDom q) ∧ ∃ G : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ G (ballDom q) ∧ ∀ t ∈ ballDom q, ballPot q (moebBall q u t) = ballPot q t + (G t).re := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.moebBall_props | exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.moebBall_props | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.Dict.Moeb.moebBall_props <;> assumption)
end _root_.GlobalTheory.T
