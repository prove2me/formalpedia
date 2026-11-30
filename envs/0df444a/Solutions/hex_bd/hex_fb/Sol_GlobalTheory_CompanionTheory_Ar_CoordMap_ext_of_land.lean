-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordMap.ext_of_land
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:15.2178+00:00
-- url     : https://prove2.me/submissions/d9262b95-5080-4a3c-bd7f-465edcfe3601

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_28.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DominatesOfCoordsRegular
import Theorems.hex_8e.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_isReduced_of_cptGen
import Theorems.hex_19.hex_c9.Thm_GlobalTheory_CompanionTheory_Ar_CoordMap_isDominant_of_all

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordMap
variable {W Y : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X X' : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'}
  {i : Ω →+* Ω'} {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.CoordMap
theorem _root_.solution {P : Scheme.{0}} {ζ : Spec (CommRingCat.of Ω') ⟶ P} (hg : IsCptGen ζ)
    (hall : ∀ q, genPt ζ ⤳ q) (U : X.Opens) (hU : IsAffineOpen U) (a b : P ⟶ X)
    (ha : ∀ w, a w ∈ U) (hb : ∀ w, b w ∈ U) (h : ζ ≫ a = ζ ≫ b) : a = b := by
  have : IsAffine U.toScheme := hU
  have := isReduced_of_cptGen hg hall
  have := isDominant_of_all hall
  have hra : Set.range a ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨w, rfl⟩; exact ha w
  have hrb : Set.range b ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]; rintro _ ⟨w, rfl⟩; exact hb w
  have e : IsOpenImmersion.lift U.ι a hra = IsOpenImmersion.lift U.ι b hrb := by
    refine ext_of_isDominant ζ ?_
    rw [← cancel_mono U.ι]
    simpa using h
  rw [← IsOpenImmersion.lift_fac U.ι a hra, ← IsOpenImmersion.lift_fac U.ι b hrb, e]
end GlobalTheory.CompanionTheory.Ar.CoordMap
