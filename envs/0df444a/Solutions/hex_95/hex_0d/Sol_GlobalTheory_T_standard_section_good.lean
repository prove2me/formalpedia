-- Prove2me | solution 1 for GlobalTheory.T.standard_section_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:17.678114+00:00
-- url     : https://prove2.me/submissions/2a1d5d3a-0d5b-4f8d-ba13-2a65853e96ef

import Mathlib
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_e8.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGoodStatement
import Theorems.hex_84.hex_12.Thm_GlobalTheory_CompanionTheory_StdGoodAd_stdGood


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
theorem _root_.solution : PositivityTheory.RgEis.StdGood := by
  first | exact @GlobalTheory.CompanionTheory.StdGoodAd.stdGood | exact GlobalTheory.CompanionTheory.StdGoodAd.stdGood | (intros; apply GlobalTheory.CompanionTheory.StdGoodAd.stdGood <;> assumption)
end _root_.GlobalTheory.T
