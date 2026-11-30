-- Prove2me | solution 1 for P2M_GlobalTheory_T_isExcisionNbhd_away_of_isUnit_mod__05e9a79cec0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:24:55.265385+00:00
-- url     : https://prove2.me/submissions/c1ba9038-972a-4c42-95a6-4c025f312b3f

import Mathlib
import Definitions.hex_ce.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayOfIsUnitMod
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_4c.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdSelf
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsExcisionNbhdAwayOfIsUnitModStatement
import Theorems.hex_82.hex_ca.Thm_GlobalTheory_EtC_isExcisionNbhd_away_of_isUnit_mod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B A' : Type) [CommRing B] [CommRing A'] [Algebra B A'] (f s : B), IsExcisionNbhd B A' f → IsUnit (Ideal.Quotient.mk (Ideal.span {f}) s) → IsExcisionNbhd B (Localization.Away (algebraMap B A' s)) f := by
  first | (exact @GlobalTheory.EtC.isExcisionNbhd_away_of_isUnit_mod) | (exact GlobalTheory.EtC.isExcisionNbhd_away_of_isUnit_mod) | (intros; apply GlobalTheory.EtC.isExcisionNbhd_away_of_isUnit_mod  <;> assumption)
end _root_.GlobalTheory.T
