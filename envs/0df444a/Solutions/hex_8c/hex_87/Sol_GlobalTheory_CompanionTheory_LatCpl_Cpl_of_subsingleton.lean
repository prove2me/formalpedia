-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCpl.Cpl.of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:31.832687+00:00
-- url     : https://prove2.me/submissions/abdc2bcb-8166-4e64-87de-fc2a945d6649

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_4b.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSum
import Definitions.hex_8d.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIsAdicComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCpl
namespace GlobalTheory.CompanionTheory.LatCpl
namespace Cpl
theorem _root_.solution (l : ℕ) (G : Type*) [AddCommGroup G] [Subsingleton G] : Cpl l G :=
  ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩
end Cpl
end GlobalTheory.CompanionTheory.LatCpl
