-- Prove2me | solution 1 for GlobalTheory.T.archimedean_unitary_representation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T17:35:17.106687+00:00
-- url     : https://prove2.me/submissions/5e050669-b7d9-491d-b0fc-7249e788d891

import Mathlib
import Definitions.hex_c1.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArchimedeanUnitaryRepresentation
import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_ef.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntEmbInjective
import Definitions.hex_66.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArchimedeanUnitaryRepresentationStatement
import Theorems.hex_62.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Dict_TmBasic_tm_basic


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (Ψ : Type) [Fintype Ψ] (j j' n g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (F : UnivFam E Ψ j j' n g Λ) (C : LatEmb F), (∀ (a b : C.Arch) τ, C.tm (a * b) τ = C.tm a τ * C.tm b τ) ∧ (∀ τ, C.tm 1 τ = 1) ∧ (∀ (a : C.Arch) τ, (C.tm a τ)ᴴ * C.gr τ * C.tm a τ = C.gr τ) ∧ ∀ τ, Continuous fun a : C.Arch => C.tm a τ := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TmBasic.tm_basic | exact GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TmBasic.tm_basic | (intros; apply GlobalTheory.CompanionTheory.Ar.Cusp.Dict.TmBasic.tm_basic <;> assumption)
end _root_.GlobalTheory.T
