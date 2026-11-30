-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.S_sub_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:10:51.241853+00:00
-- url     : https://prove2.me/submissions/b5361c33-6a8f-4cb7-94e6-c2628a220e0f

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
theorem _root_.solution (H : Matrix (Fin n) (Fin n) ℂ) (x x' y : Fin n → ℂ) :
    S H (x - x') y = S H x y - S H x' y := by
  unfold S
  rw [star_sub, sub_dotProduct]
end GlobalTheory.HermitianSignatureForms
