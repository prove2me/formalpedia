-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve.HasDeg.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:08:39.522905+00:00
-- url     : https://prove2.me/submissions/07108e56-0a41-4f68-86fc-d1354f3c9ae7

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
namespace HasDeg
theorem _root_.solution {Γ : FibreCurve ξ ϖ} (h : Γ.HasDeg L d) (n : ℕ) (hn : 0 < n) :
    (Γ.scale n hn).HasDeg L (n * d) := by
  obtain ⟨e, f, r, he, hf, hr, hfin, hd⟩ := h
  refine ⟨e, f, r, he, hf, hr, hfin, ?_⟩
  rw [← hd, mul_finsum]
  exact finsum_congr fun i => by
    change ((n * Γ.C.w i : ℕ) : ℤ) * _ = _
    rw [Nat.cast_mul, mul_assoc]
    rfl
end HasDeg
end GlobalTheory.CompanionTheory.Ar.Flat.FibreCurve
