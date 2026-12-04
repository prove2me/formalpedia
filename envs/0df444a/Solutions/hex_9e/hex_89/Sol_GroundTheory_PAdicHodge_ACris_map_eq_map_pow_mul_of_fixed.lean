-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.map_eq_map_pow_mul_of_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:42.266669+00:00
-- url     : https://prove2.me/submissions/c7a5fba8-e7e4-4b80-a75e-0e0098c815dd

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {S R E D : Type*} [CommRing S] [CommRing R] [CommRing E] [CommRing D]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (g : S →+* R) (f : R →+* R) (ψ : S → S) {y c₀ : S} {t c x : R}
    {n : ℕ} (hc : g c₀ = c) (hy : g y = t ^ n * x) (hx : f x = x)
    (h : g (ψ^[1] y) = (c ^ 1 * t) ^ n * f^[1] x) : g (ψ y) = g (c₀ ^ n * y) := by
  rw [Function.iterate_one, Function.iterate_one, hx] at h
  rw [h, map_mul, map_pow, hc, hy]
  ring
end GroundTheory.PAdicHodge.ACris
