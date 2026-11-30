-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat.degZero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:17:20.009805+00:00
-- url     : https://prove2.me/submissions/4587cdb4-9b8f-4496-8f81-012ba504fbac

import Mathlib
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
import Theorems.hex_39.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_Flat_HodgeDeterminantLattice_hasDeg_detLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
open HodgeDeterminantLattice
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [Field E] [NumberField E] {V : Type} [AddCommGroup V] [Module Ω V]
  {L : Lat ξ V} {ρ : 𝓞 E →+* Module.End Ω V} {bar : 𝓞 E ≃+* 𝓞 E} {r : ℕ} (𝓗 : HodgeLat L ρ bar r) (σ : E →+* Ω)
namespace GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
theorem _root_.solution {u : Fin r → V × Module.Dual Ω V} (hu : LinearIndependent Ω u)
    (hsp : Submodule.span Ω (Set.range u) = HT.eigSp 𝓗.ρH σ) (ϖ : Ω) :
    𝓗.DegZero σ ϖ ↔ NumTrivMod (detLat (𝓗.quot σ) u) ϖ :=
  ⟨fun h => h u hu hsp, fun h _ hu' hsp' Γ => hasDeg_detLat hu' hu
    (fun i => by rw [hsp', ← hsp]; exact Submodule.subset_span ⟨i, rfl⟩) (h Γ)⟩
end GlobalTheory.CompanionTheory.Ar.Flat.HodgeLat
