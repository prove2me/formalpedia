-- Prove2me | solution 1 for GroundTheory.PAdicHodge.map_pow_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:34:43.955913+00:00
-- url     : https://prove2.me/submissions/2c0a2f6b-9a9a-48ef-b5dd-870f828d84b7

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants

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
open _root_.WittVector Polynomial
variable {R S T L : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing L]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (g : S →+* R) {c : S} {c' : R} (hc : g c = c') (n m : ℕ) (t : S) :
    g ((c ^ n * t) ^ m) = (c' ^ n * g t) ^ m := by
  rw [map_pow, map_mul, map_pow, hc]
end GroundTheory.PAdicHodge
