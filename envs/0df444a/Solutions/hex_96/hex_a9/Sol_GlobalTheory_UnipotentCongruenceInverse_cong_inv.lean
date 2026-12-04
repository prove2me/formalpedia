-- Prove2me | solution 1 for GlobalTheory.UnipotentCongruenceInverse.cong_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:30:40.916117+00:00
-- url     : https://prove2.me/submissions/8b610163-194c-4992-bb5d-f2e1560a4ff8

import Definitions.hex_7a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagWZero
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_91.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Decomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.UnipotentCongruenceInverse
variable {R M : Type} [CommRing R] [Ring M] [Algebra R M]
namespace GlobalTheory.UnipotentCongruenceInverse
theorem _root_.solution {e : R} {x y : M} (hx : (1 - e) • (x - 1) = 0) (hxy : y * x = 1) :
    (1 - e) • (y - 1) = 0 := by
  have h1 : y - 1 = -(y * (x - 1)) := by rw [mul_sub, hxy, mul_one]; abel
  rw [h1, smul_neg, ← mul_smul_comm, hx, mul_zero, neg_zero]
end GlobalTheory.UnipotentCongruenceInverse
