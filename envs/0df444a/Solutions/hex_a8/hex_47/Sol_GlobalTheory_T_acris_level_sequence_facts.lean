-- Prove2me | solution 1 for GlobalTheory.T.acris_level_sequence_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:07:48.310684+00:00
-- url     : https://prove2.me/submissions/5b4171f9-e202-4b09-bffb-32d67c7022c3

import Mathlib
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelSequenceFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_2d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelSequenceFactsStatement
import Theorems.hex_7d.hex_7b.Thm_GlobalTheory_CompanionTheory_LSeq_racrSeq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], CrystallineSemistableComparison.D.RAcrSeq l := by
  first | exact @GlobalTheory.CompanionTheory.LSeq.racrSeq | exact GlobalTheory.CompanionTheory.LSeq.racrSeq | (intros; apply GlobalTheory.CompanionTheory.LSeq.racrSeq <;> assumption)
end _root_.GlobalTheory.T
