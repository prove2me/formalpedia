-- Prove2me | solution 1 for GlobalTheory.form_conjTranspose_mul_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:14:47.748256+00:00
-- url     : https://prove2.me/submissions/74be1184-1290-48b5-b8ae-5fd90105743e

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_c1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormNegOnOrthogonalOfPositiveIndexOne
import Definitions.hex_6e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveEigenvectorOfSimilitudeUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {n : ℕ} (A g : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    star u ⬝ᵥ (gᴴ * A * g) *ᵥ v = star (g *ᵥ u) ⬝ᵥ A *ᵥ (g *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]
end GlobalTheory
