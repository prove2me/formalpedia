-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.normSq_adapted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:42:31.133082+00:00
-- url     : https://prove2.me/submissions/ccad8d3b-d92b-4111-8a8b-e8e7b080d644

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_76.hex_25.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormSqEqAdaptedFrameSum
import Theorems.hex_b5.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_AdaptedLen_normSq_eq_adapted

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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F) (R : RiemLat E g Λ) (A : Ψ → Matrix (Fin (j + j')) (Sg j j') ℂ), R.form = F.form → C.IsAdapted R A → ∀ x, R.normSq x = 2 * C.c * ∑ τ, (star (C.cinv (A τ) τ *ᵥ C.vec x τ) ⬝ᵥ (C.cinv (A τ) τ *ᵥ C.vec x τ)).re := by
  intro E _ _ _ Ψ _ j j' n g Λ _ _ F C R A hR h x
  exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen.normSq_eq_adapted hR h x
end GlobalTheory.CompanionTheory.Ar.Cusp.Dict.AdaptedLen
