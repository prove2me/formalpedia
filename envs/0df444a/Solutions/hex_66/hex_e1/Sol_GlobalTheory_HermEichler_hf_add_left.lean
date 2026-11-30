-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:00:13.586934+00:00
-- url     : https://prove2.me/submissions/7aeb90d3-2780-43a8-a9dd-a57e95ee15d6

import Mathlib
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HfMulVecMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.HermEichler
variable {R : Type} [CommRing R] (c : R →+* R) {n m : ℕ} (J : Matrix (Fin n) (Fin n) R)
namespace GlobalTheory.HermEichler
theorem _root_.solution (v v' w : Fin n → R) : hf c J (v + v') w = hf c J v w + hf c J v' w := by
  simp [hf, add_dotProduct]
end GlobalTheory.HermEichler
