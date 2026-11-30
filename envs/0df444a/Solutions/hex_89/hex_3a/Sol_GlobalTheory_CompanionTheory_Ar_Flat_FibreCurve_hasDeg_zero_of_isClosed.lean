-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.hasDeg_zero_of_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:26:39.068863+00:00
-- url     : https://prove2.me/submissions/89e4bec3-2b46-485a-9d16-4e02a28fd210

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes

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
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
attribute [instance] FibreCurve.fk FibreCurve.fκ FibreCurve.alg
open GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
open ProjectiveLinePlaces
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ϖ : Ω} (Γ : FibreCurve ξ ϖ) {L L' M : Lat ξ Ω} {d d' : ℤ}
variable {Γ}
variable (Γ)
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
theorem _root_.solution (hc : IsClosed ({centre Γ.η} : Set X)) {e : Ω}
    (he : L.IsGenAt ⟨centre Γ.η, Γ.η_spec⟩ e) : Γ.HasDeg L 0 :=
  Γ.hasDeg_zero_of_gen he fun i => by
    have h : (⟨centre (Γ.z i), Γ.z_spec i⟩ : Cpt ξ) = ⟨centre Γ.η, Γ.η_spec⟩ :=
      Subtype.ext ((Γ.generic_centre_specializes i).mem_closed hc rfl)
    rw [h]
    exact he
end GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
