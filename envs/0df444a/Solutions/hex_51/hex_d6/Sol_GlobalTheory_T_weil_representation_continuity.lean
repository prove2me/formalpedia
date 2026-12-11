-- Prove2me | solution 1 for GlobalTheory.T.weil_representation_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:48:01.276711+00:00
-- url     : https://prove2.me/submissions/e39ba891-8f36-4c43-a782-243773c901be

import Mathlib
import Definitions.hex_d8.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationContinuity
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_00.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationContinuityStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_17.hex_bb.Thm_GlobalTheory_CompanionTheory_ThTot_weilCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : WeilCont := by
  first | exact @GlobalTheory.CompanionTheory.ThTot.weilCont | exact GlobalTheory.CompanionTheory.ThTot.weilCont | (intros; apply GlobalTheory.CompanionTheory.ThTot.weilCont <;> assumption)
end _root_.GlobalTheory.T
