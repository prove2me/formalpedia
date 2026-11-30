-- Prove2me | solution 1 for GlobalTheory.T.aeval_eq_zero_of_sq_eq_zero_of_posDef_similitude
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:59:45.523541+00:00
-- url     : https://prove2.me/submissions/0da351c7-0e98-4ab0-8a0f-0cb8bb4d03af

import Mathlib
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfSqEqZeroOfPosDefSimilitude
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_22.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalEqZeroOfSqEqZeroOfPosDefSimilitudeStatement
import Theorems.hex_bc.hex_dc.Thm_GlobalTheory_aeval_eq_zero_of_mul_self_eq_zero_of_similitude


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (H M : Matrix (Fin n) (Fin n) ℂ) (s : ℝ), H.PosDef → 0 < s → Mᴴ * H * M = (s : ℂ) • H → ∀ P : Polynomial ℂ, Polynomial.aeval M P * Polynomial.aeval M P = 0 → Polynomial.aeval M P = 0 := by
  first | (exact @GlobalTheory.aeval_eq_zero_of_mul_self_eq_zero_of_similitude) | (exact GlobalTheory.aeval_eq_zero_of_mul_self_eq_zero_of_similitude) | (intros; apply GlobalTheory.aeval_eq_zero_of_mul_self_eq_zero_of_similitude  <;> assumption)
end _root_.GlobalTheory.T
