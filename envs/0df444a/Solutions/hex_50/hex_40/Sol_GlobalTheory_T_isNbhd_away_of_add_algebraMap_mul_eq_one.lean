-- Prove2me | solution 1 for GlobalTheory.T.isNbhd_away_of_add_algebraMap_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:20:51.218686+00:00
-- url     : https://prove2.me/submissions/8c4b4484-5fc9-453b-bded-644ba7aafb89

import Mathlib
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNbhdAwayOfAddMulEqOne
import Mathlib
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_19.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNbhdAwayOfAddMulEqOneStatement
import Theorems.hex_45.hex_aa.Thm_GlobalTheory_AffineCurveNbhd_isNbhd_away_of_add_mul_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AffineCurveNbhd
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A' : Type) [CommRing B] [CommRing A'] [Algebra B A'] (f : B) (h c : A'), IsNbhd B A' f → h + algebraMap B A' f * c = 1 → IsNbhd B (Localization.Away h) f := by
  first | (exact @GlobalTheory.AffineCurveNbhd.isNbhd_away_of_add_mul_eq_one) | (exact GlobalTheory.AffineCurveNbhd.isNbhd_away_of_add_mul_eq_one) | (intros; apply GlobalTheory.AffineCurveNbhd.isNbhd_away_of_add_mul_eq_one <;> assumption)
end _root_.GlobalTheory.T
