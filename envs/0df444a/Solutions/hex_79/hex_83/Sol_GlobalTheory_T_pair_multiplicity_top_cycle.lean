-- Prove2me | solution 1 for GlobalTheory.T.pair_multiplicity_top_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:05:12.246162+00:00
-- url     : https://prove2.me/submissions/c3a78a51-c816-47b6-90fc-ce87df5807b8

import Mathlib
import Definitions.hex_dd.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycle
import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_8c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityTopCycleStatement
import Theorems.hex_36.hex_36.Thm_GlobalTheory_CompanionTheory_PairMult_TopCycQ_topCyc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.PairMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.PairMult.TopCyc := by
  first | exact @GlobalTheory.CompanionTheory.PairMult.TopCycQ.topCyc | exact GlobalTheory.CompanionTheory.PairMult.TopCycQ.topCyc | (intros; apply GlobalTheory.CompanionTheory.PairMult.TopCycQ.topCyc <;> assumption)
end _root_.GlobalTheory.T
