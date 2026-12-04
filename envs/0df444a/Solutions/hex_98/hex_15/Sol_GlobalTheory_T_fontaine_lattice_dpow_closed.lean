-- Prove2me | solution 1 for GlobalTheory.T.fontaine_lattice_dpow_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:49:17.899614+00:00
-- url     : https://prove2.me/submissions/ac6c4c44-0c64-41f5-8b1a-b9c6b8fa429b

import Mathlib
import Definitions.hex_d8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosed
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_14.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosedStatement
import Theorems.hex_cf.hex_a4.Thm_GlobalTheory_CompanionTheory_LatCHc_hc_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (M k : ℕ), Lat.DPClosed (Lat.ι (Lat.fk l k) (xi0 l) l M) (Lat.γB (Lat.fk l k) (xi0 l)) := by
  first | exact @GlobalTheory.CompanionTheory.LatCHc.hc_k | exact GlobalTheory.CompanionTheory.LatCHc.hc_k | (intros; apply GlobalTheory.CompanionTheory.LatCHc.hc_k <;> assumption)
end _root_.GlobalTheory.T
