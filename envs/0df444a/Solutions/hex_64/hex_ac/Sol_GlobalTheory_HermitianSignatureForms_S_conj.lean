-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.S_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:33.572253+00:00
-- url     : https://prove2.me/submissions/3717da98-a30b-4abc-9aa2-1d54f386afed

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}
namespace GlobalTheory.HermitianSignatureForms
theorem _root_.solution (P D : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    S (Pᴴ * D * P) x y = S D (P *ᵥ x) (P *ᵥ y) := by
  unfold S
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
end GlobalTheory.HermitianSignatureForms
