-- Prove2me | solution 1 for GlobalTheory.T.matching_word_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:14:10.236183+00:00
-- url     : https://prove2.me/submissions/26e13ef9-bb55-41b8-9a73-f9d46cbf1da2

import Mathlib
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_2d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOfStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a3.hex_b2.Thm_GlobalTheory_CompanionTheory_MatchWord_matchLMWordOf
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
theorem _root_.solution : PositivityTheory.Rg.BcB.F.MLM.MatchLMWordOf := by
  first | exact @GlobalTheory.CompanionTheory.MatchWord.matchLMWordOf | exact GlobalTheory.CompanionTheory.MatchWord.matchLMWordOf | (intros; apply GlobalTheory.CompanionTheory.MatchWord.matchLMWordOf <;> assumption)
end _root_.GlobalTheory.T
