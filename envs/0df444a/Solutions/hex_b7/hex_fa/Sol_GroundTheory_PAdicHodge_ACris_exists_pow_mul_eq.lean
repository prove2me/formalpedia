-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_pow_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:19:04.780048+00:00
-- url     : https://prove2.me/submissions/aaf13cfa-3525-4f6d-b21d-7baee507217a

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
theorem _root_.solution {u : R} (hu : IsUnit u) (n : ℕ) (z : R) : ∃ x : R, u ^ n * x = z :=
  ⟨↑(hu.unit⁻¹) ^ n * z, by rw [← mul_assoc, ← mul_pow, IsUnit.mul_val_inv, one_pow, one_mul]⟩
end GroundTheory.PAdicHodge.ACris
