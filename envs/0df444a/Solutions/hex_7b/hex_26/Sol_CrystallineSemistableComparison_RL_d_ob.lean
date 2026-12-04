-- Prove2me | solution 1 for CrystallineSemistableComparison.RL.d_ob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:20:14.336281+00:00
-- url     : https://prove2.me/submissions/b73e3955-71bc-45f3-8a0d-6160b12a21de

import Mathlib
import Definitions.hex_cf.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingFactsStatement
import Definitions.hex_bc.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelOneFactsStatement
import Definitions.hex_2d.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisLevelSequenceFactsStatement
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_7c.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_AcrisModLBaseChange
import Theorems.hex_a2.hex_e5.Thm_GlobalTheory_T_integral_ring_facts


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
namespace CrystallineSemistableComparison.RL
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], CrystallineSemistableComparison.D.ObFacts l := GlobalTheory.T.integral_ring_facts
end CrystallineSemistableComparison.RL
