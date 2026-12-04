-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.map_pow_mul_eq_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:48.530113+00:00
-- url     : https://prove2.me/submissions/ef3fb6d9-4403-4c6d-ace4-89eb01ae332d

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
theorem _root_.solution (ι : R →+* E) {t x r : R} {τ e : E} {n : ℕ} (ht : ι t = τ)
    (h : t ^ n * x = r) (hr : ι r = e) : τ ^ n * ι x = e := by
  rw [← ht, ← map_pow, ← map_mul, h, hr]
end GroundTheory.PAdicHodge.ACris
