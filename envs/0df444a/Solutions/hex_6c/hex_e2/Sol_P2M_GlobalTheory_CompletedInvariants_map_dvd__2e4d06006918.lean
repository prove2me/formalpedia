-- Prove2me | solution 1 for P2M_GlobalTheory_CompletedInvariants_map_dvd__2e4d06006918
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:15:34.74193+00:00
-- url     : https://prove2.me/submissions/ab528c0d-f065-4a24-b260-bacb34e06256

import Mathlib
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletedLocalisationInvariants

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
open GlobalTheory
open GlobalTheory.CompletedInvariants
namespace GlobalTheory.CompletedInvariants
theorem _root_.solution {O R S : Type} [CommRing O] [CommRing R] [CommRing S] [Algebra O R] [Algebra O S]
    (f : R →ₐ[O] S) (p k : ℕ) {z : R} (h : (p : R) ^ k ∣ z) : (p : S) ^ k ∣ f z := by
  have := map_dvd f h
  simpa using this
end GlobalTheory.CompletedInvariants
