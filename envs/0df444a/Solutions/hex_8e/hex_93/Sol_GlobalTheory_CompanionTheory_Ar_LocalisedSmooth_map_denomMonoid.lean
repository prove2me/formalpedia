-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocalisedSmooth.map_denomMonoid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:20:23.130991+00:00
-- url     : https://prove2.me/submissions/4863bc26-6ead-4f7c-badb-5fe4ba0c694a

import Mathlib
import Definitions.hex_73.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothMapLocalizationCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocalisedSmooth
namespace GlobalTheory.CompanionTheory.Ar.LocalisedSmooth
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : R) :
    (denomMonoid c).map f = denomMonoid (f c) := by
  ext x
  constructor
  · rintro ⟨_, ⟨n, k, hn, rfl⟩, rfl⟩
    exact ⟨n, k, hn, by simp⟩
  · rintro ⟨n, k, hn, rfl⟩
    exact ⟨_, ⟨n, k, hn, rfl⟩, by simp⟩
end GlobalTheory.CompanionTheory.Ar.LocalisedSmooth
