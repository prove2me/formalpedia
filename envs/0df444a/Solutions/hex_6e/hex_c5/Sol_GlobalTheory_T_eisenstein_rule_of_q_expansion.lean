-- Prove2me | solution 1 for GlobalTheory.T.eisenstein_rule_of_q_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T10:51:35.141471+00:00
-- url     : https://prove2.me/submissions/64c51671-2333-4119-b903-675a88f8fd50

import Mathlib
import Definitions.hex_26.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansion
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_05.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinRuleOfQExpansionStatement
import Theorems.hex_bc.hex_73.Thm_GlobalTheory_EisRuleProof_eisRule_of
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LatVal GlobalTheory.LatJet
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.RealMult.QExpansionOnAll → EisExp → EisMod → EisFourier → TorusForm → EisRule := by
  first | exact @GlobalTheory.EisRuleProof.eisRule_of | exact GlobalTheory.EisRuleProof.eisRule_of | (intros; apply GlobalTheory.EisRuleProof.eisRule_of <;> assumption)
end _root_.GlobalTheory.T
