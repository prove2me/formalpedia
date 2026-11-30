-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.chartVal_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:14:23.471265+00:00
-- url     : https://prove2.me/submissions/258443c8-443d-481a-be5c-e7402553df58

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {g : rees o x} (hu : IsUnit (ev g)) {d : ℕ} (hg : g ∈ grading o x d) (n : ℕ)
    (a : rees o x) (ha : a ∈ grading o x (n • d)) :
    chartVal g hu (Away.mk (grading o x) hg n a ha) * ev g ^ n = ev a := by
  have h1 : (Localization.mk a ⟨g ^ n, n, rfl⟩ : Localization.Away g) *
      algebraMap _ _ (g ^ n) = algebraMap _ _ a := by
    rw [Localization.mk_eq_mk']
    exact IsLocalization.mk'_spec _ _ _
  have h2 := congrArg (locVal g hu) h1
  rw [map_mul] at h2
  have h3 : ∀ b : rees o x, locVal g hu (algebraMap _ _ b) = ev b := fun b =>
    IsLocalization.Away.lift_eq g hu b
  rw [h3, h3, map_pow] at h2
  rw [← h2]
  simp only [chartVal, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk]
end GlobalTheory.CompanionTheory.Ar.ClSch
