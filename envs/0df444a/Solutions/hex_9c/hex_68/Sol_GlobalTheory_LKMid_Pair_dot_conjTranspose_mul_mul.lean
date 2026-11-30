-- Prove2me | solution 1 for GlobalTheory.LKMid.Pair.dot_conjTranspose_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:40:52.289652+00:00
-- url     : https://prove2.me/submissions/49801f5a-86f0-45df-8592-8c7d6d1e42d3

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_a4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairGramInvCongruentStatement
import Definitions.hex_8e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairHermitianFormInvertibleSimilitudeStatement
import Definitions.hex_cc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkNormSqEqSimilitudeFactorStatement
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOneStatement
import Definitions.hex_78.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotConjTransposeMulMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.Pair
namespace GlobalTheory.LKMid.Pair
theorem _root_.solution {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℂ) (y z : Fin n → ℂ) :
    star y ⬝ᵥ (Mᴴ * N * M) *ᵥ z = star (M *ᵥ y) ⬝ᵥ N *ᵥ (M *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
end GlobalTheory.LKMid.Pair
