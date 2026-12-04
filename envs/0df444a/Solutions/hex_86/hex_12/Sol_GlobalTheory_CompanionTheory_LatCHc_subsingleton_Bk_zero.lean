-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHc.subsingleton_Bk_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:35:18.601633+00:00
-- url     : https://prove2.me/submissions/7332957c-e218-4fb7-9c0a-2dc27bdd160e

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Definitions.hex_ea.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeDpowClosedOfHyp
import Definitions.hex_d8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FontaineLatticeDpowClosed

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
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHc
namespace GlobalTheory.CompanionTheory.LatCHc
theorem _root_.solution (l : ℕ) [Fact l.Prime] : Subsingleton (Lat.Bk l 0) := by
  refine Ideal.Quotient.subsingleton_iff.2 ?_
  rw [pow_zero, Ideal.span_singleton_one]
end GlobalTheory.CompanionTheory.LatCHc
