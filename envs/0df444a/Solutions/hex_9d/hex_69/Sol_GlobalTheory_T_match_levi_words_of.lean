-- Prove2me | solution 1 for GlobalTheory.T.match_levi_words_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:57:55.902255+00:00
-- url     : https://prove2.me/submissions/9584f056-3b2f-498d-9285-22a606b79b09

import Mathlib
import Definitions.hex_95.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchLeviWordsOf
import Definitions.hex_9b.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_SplitPlaceGeneratorPowers
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMatrixIntegralCompLinearEquivDetStatement
import Definitions.hex_53.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchLeviWordsOfStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_5c.Thm_GlobalTheory_CompanionTheory_LeviMatchingWords_matchLMWordSOf
import Theorems.hex_8e.hex_8f.Thm_GlobalTheory_CompanionTheory_MatchWordS_matchLMWordSOf
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.Rg.BcB.F.MLM.MatchLMWordSOf := by
  first | exact @GlobalTheory.CompanionTheory.LeviMatchingWords.matchLMWordSOf | exact GlobalTheory.CompanionTheory.LeviMatchingWords.matchLMWordSOf | (intros; apply GlobalTheory.CompanionTheory.LeviMatchingWords.matchLMWordSOf <;> assumption)
end _root_.GlobalTheory.T
