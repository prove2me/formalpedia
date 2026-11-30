-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.S_sub_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:10:52.15877+00:00
-- url     : https://prove2.me/submissions/8d8f3be7-f86b-44bf-b973-1626358d5322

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
theorem _root_.solution (H : Matrix (Fin n) (Fin n) ℂ) (x y y' : Fin n → ℂ) :
    S H x (y - y') = S H x y - S H x y' := by
  unfold S
  rw [mulVec_sub, dotProduct_sub]
end GlobalTheory.HermitianSignatureForms
