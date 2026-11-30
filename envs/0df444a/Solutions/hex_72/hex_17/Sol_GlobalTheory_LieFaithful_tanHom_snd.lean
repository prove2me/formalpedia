-- Prove2me | solution 1 for GlobalTheory.LieFaithful.tanHom_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:08:58.068922+00:00
-- url     : https://prove2.me/submissions/67edfb9d-eed5-40e9-9b74-61383cef7138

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
theorem _root_.solution (lam : (RingHom.ker ev).Cotangent →ₗ[k] k) (x : R) :
    (tanHom ev lam x).snd = lam (cotPart ev x) := by
  simp [tanHom]
end GlobalTheory.LieFaithful
