-- Prove2me | solution 1 for UpperTheory.Lit.heckeLAdicCharacterCrystalline_of_deRham
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:35:14.657955+00:00
-- url     : https://prove2.me/submissions/c034cde3-172a-4575-9b87-6338a94e3e58

import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_4a.hex_ca.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_ModularityOfHyps
import Definitions.hex_bf.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_CuspOfPair
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_a0.hex_b7.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_LitCharCrys
import Theorems.hex_cc.hex_51.Thm_GlobalTheory_Published_CharCrysModel_of_hypotheses_m_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
namespace UpperTheory.Lit
theorem _root_.solution (h1 : GlobalTheory.Published.HeckeLAdicCharacterDeRham) (h2 : GlobalTheory.Published.DeRhamPotSemistable)
    (h3 : GlobalTheory.Published.AlgebraicCharacterWD) (h4 : _root_.UpperTheory.Zero.LLC.RecTExists) : GlobalTheory.Published.HeckeLAdicCharacterCrystalline :=
  _root_.GlobalTheory.Published.CharCrysModel.of_hypotheses_m_alt h1 h2 h3 h4
end UpperTheory.Lit
