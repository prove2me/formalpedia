-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_smul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:59:12.436908+00:00
-- url     : https://prove2.me/submissions/47fe9c5c-fcdf-4071-a3b6-c948571cface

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
theorem _root_.solution (a : R) (v w : Fin n → R) : hf c J v (a • w) = c a * hf c J v w := by
  have : (fun i => c ((a • w) i)) = c a • (fun i => c (w i)) := by
    funext i; simp
  rw [hf, this, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl
end GlobalTheory.HermEichler
