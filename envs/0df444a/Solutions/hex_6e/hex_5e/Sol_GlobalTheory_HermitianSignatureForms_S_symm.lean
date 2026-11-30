-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.S_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:11:01.315623+00:00
-- url     : https://prove2.me/submissions/27b2500b-f6a3-41f5-b35a-dd0e24329aa0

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
theorem _root_.solution {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (x y : Fin n → ℂ) :
    S H y x = (starRingEnd ℂ) (S H x y) := by
  unfold S
  change _ = star _
  rw [← star_dotProduct_star, star_star, star_mulVec, hH.eq, ← dotProduct_mulVec]
end GlobalTheory.HermitianSignatureForms
