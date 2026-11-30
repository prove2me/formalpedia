-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_add_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:56:18.275776+00:00
-- url     : https://prove2.me/submissions/0501cbfe-722a-43b4-9b99-2d9b48ab33e3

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
theorem _root_.solution (v w w' : Fin n → R) : hf c J v (w + w') = hf c J v w + hf c J v w' := by
  have : (fun i => c ((w + w') i)) = (fun i => c (w i)) + (fun i => c (w' i)) := by
    funext i; simp
  rw [hf, this, Matrix.mulVec_add, dotProduct_add]; rfl
end GlobalTheory.HermEichler
