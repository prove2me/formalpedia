-- Prove2me | solution 1 for GlobalTheory.LieFaithful.ker_eq_maximalIdeal_of_algHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:32:30.986258+00:00
-- url     : https://prove2.me/submissions/c91f9759-c581-4345-8d22-9a476a60d934

import Mathlib
import Definitions.hex_c7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfCommuteDoubling

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieFaithful
open IsLocalRing
variable {k R : Type} [Field k] [CommRing R] [Algebra k R] (ev : R →ₐ[k] k)
namespace GlobalTheory.LieFaithful
theorem _root_.solution [IsLocalRing R] : RingHom.ker ev = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective (ev : R →+* k)
    (fun a => ⟨algebraMap k R a, by simp⟩))
end GlobalTheory.LieFaithful
