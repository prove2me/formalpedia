-- Prove2me | solution 1 for GlobalTheory.SymSqForm.conj_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:45.965803+00:00
-- url     : https://prove2.me/submissions/b2e648d8-77ab-4f11-994b-9ca4eb0f9141

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open GlobalTheory.SymSqForm
variable {n : ℕ}
namespace GlobalTheory.SymSqForm
theorem _root_.solution (k : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    k * Q x y * kᵀ = Q (k *ᵥ x) (k *ᵥ y) := by
  unfold Q
  rw [mul_add, add_mul, mul_vecMulVec, mul_vecMulVec, vecMulVec_mul, vecMulVec_mul,
    vecMul_transpose, vecMul_transpose]
end GlobalTheory.SymSqForm
