-- Prove2me | solution 1 for GlobalTheory.PositiveDefiniteFormIdentities.form_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:09:45.523052+00:00
-- url     : https://prove2.me/submissions/98da0643-7e3b-49d4-a764-fc91327673cc

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeSignatureOnePreservesPosDefForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory GlobalTheory.PositiveDefiniteFormIdentities
namespace GlobalTheory.PositiveDefiniteFormIdentities
theorem _root_.solution {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) (x y : Fin n → ℂ) :
    star y ⬝ᵥ Q *ᵥ x = star (star x ⬝ᵥ Q *ᵥ y) := by
  rw [star_dotProduct, star_mulVec, hQ.eq, ← dotProduct_mulVec]
end GlobalTheory.PositiveDefiniteFormIdentities
