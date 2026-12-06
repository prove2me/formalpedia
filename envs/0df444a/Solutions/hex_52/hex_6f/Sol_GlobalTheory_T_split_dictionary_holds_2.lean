-- Prove2me | solution 2 for GlobalTheory.T.split_dictionary_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:42:53.588825+00:00
-- url     : https://prove2.me/submissions/3251d7b8-3c04-4a5f-bc80-ac8005eb384d

import Mathlib
import Definitions.hex_1d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitDictionaryHolds
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_18.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitDictionaryHoldsStatement
import Theorems.hex_16.hex_25.Thm_GlobalTheory_CompanionTheory_SplitPlace_splitDict
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.BcB.F.Eig
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SplitDict := by
  first | exact @GlobalTheory.CompanionTheory.SplitPlace.splitDict | exact GlobalTheory.CompanionTheory.SplitPlace.splitDict | (intros; apply GlobalTheory.CompanionTheory.SplitPlace.splitDict <;> assumption)
end _root_.GlobalTheory.T
