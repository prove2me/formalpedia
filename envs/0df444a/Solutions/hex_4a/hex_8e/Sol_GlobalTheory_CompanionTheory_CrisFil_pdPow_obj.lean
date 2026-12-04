-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisFil.pdPow_obj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:51:58.022383+00:00
-- url     : https://prove2.me/submissions/ac8aeb8c-2981-4929-a91e-813614e4cc03

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_df.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OmMorImg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
universe w w' v u v' u'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisFil
variable {b b' : Base} {L : b.Fun} {L' : b'.Fun} {σ : b.R →+* b'.R}
namespace GlobalTheory.CompanionTheory.CrisFil
theorem _root_.solution (m : GlobalTheory.LogCris.Mor L L' σ) (T : Thick L') (r : ℕ) : (m.obj T).pdPow r = T.pdPow r := rfl
end GlobalTheory.CompanionTheory.CrisFil
