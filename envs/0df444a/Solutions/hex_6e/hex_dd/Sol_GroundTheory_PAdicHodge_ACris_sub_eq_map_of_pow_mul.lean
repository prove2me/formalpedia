-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.sub_eq_map_of_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:19:04.17154+00:00
-- url     : https://prove2.me/submissions/89293b8b-db97-49e2-ad8f-a2d76ec13f3b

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
theorem _root_.solution {F : Type*} [Field F] (j : D →+* F) {T w c a : D} {z X : F} {n : ℕ}
    (hT : j T ≠ 0) (hX : j T ^ n * X = j a) (hz : z * j T ^ n = j w) (hc : c * T ^ n = a - w) :
    X - z = j c := by
  apply mul_right_cancel₀ (pow_ne_zero n hT)
  rw [sub_mul, mul_comm X, hX, hz, ← map_sub, ← hc, map_mul, map_pow]
end GroundTheory.PAdicHodge.ACris
