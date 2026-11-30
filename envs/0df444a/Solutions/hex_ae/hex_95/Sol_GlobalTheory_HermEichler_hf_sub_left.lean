-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:58:20.204892+00:00
-- url     : https://prove2.me/submissions/eab06b12-1895-434c-a797-e3d28ff6130b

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
theorem _root_.solution (v v' w : Fin n → R) : hf c J (v - v') w = hf c J v w - hf c J v' w := by
  simp [hf, sub_dotProduct]
end GlobalTheory.HermEichler
