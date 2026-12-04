-- Prove2me | solution 1 for GlobalTheory.T.acris_level_one_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:35:48.114301+00:00
-- url     : https://prove2.me/submissions/75dee33e-fe48-48cb-8bd1-18a3b2e2a5b4

import Mathlib
import Definitions.hex_a5.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelOneFacts
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_bc.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelOneFactsStatement
import Theorems.hex_2f.hex_cb.Thm_GlobalTheory_CompanionTheory_ACrisMod_acr1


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], CrystallineSemistableComparison.D.RAcr1 l := by
  first | exact @GlobalTheory.CompanionTheory.ACrisMod.acr1 | exact GlobalTheory.CompanionTheory.ACrisMod.acr1 | (intros; apply GlobalTheory.CompanionTheory.ACrisMod.acr1 <;> assumption)
end _root_.GlobalTheory.T
