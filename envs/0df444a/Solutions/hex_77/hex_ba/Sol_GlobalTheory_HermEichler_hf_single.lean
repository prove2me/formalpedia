-- Prove2me | solution 1 for GlobalTheory.HermEichler.hf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:27.881854+00:00
-- url     : https://prove2.me/submissions/2c7e53c1-28ab-4a56-aa31-015ca7025177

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
theorem _root_.solution (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    hf c M (Pi.single i 1) (Pi.single j 1) = M i j := by
  have : (fun k => c ((Pi.single j (1 : R) : Fin n → R) k)) = Pi.single j 1 := by
    funext k; by_cases h : k = j
    · subst h; simp
    · simp [Pi.single_apply, h]
  rw [hf, this, Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl
end GlobalTheory.HermEichler
