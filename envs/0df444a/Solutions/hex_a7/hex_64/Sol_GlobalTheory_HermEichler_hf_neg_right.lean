-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:29.641828+00:00
-- url     : https://prove2.me/submissions/9b96b36f-5e6a-4f37-95fe-9e435f3ad87b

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
theorem _root_.solution (v w : Fin n → R) : hf c J v (-w) = -hf c J v w := by
  have : (fun i => c ((-w) i)) = -(fun i => c (w i)) := by
    funext i; simp
  rw [hf, this, Matrix.mulVec_neg, dotProduct_neg]; rfl
end GlobalTheory.HermEichler
