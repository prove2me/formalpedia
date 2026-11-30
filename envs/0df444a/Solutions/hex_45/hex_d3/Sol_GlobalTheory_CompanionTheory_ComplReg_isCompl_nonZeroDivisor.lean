-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ComplReg.isCompl_nonZeroDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:32:20.333967+00:00
-- url     : https://prove2.me/submissions/4059ad6a-5885-4be9-a9e4-87c78aa50dca

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_07.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonZeroDivisorOfDenseOfStrict
import Definitions.hex_62.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsComplNonZeroDivisor
import Theorems.hex_1e.hex_00.Thm_GlobalTheory_CompanionTheory_ComplReg_nonZeroDivisor_of_dense_of_strict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ComplReg
namespace GlobalTheory.CompanionTheory.ComplReg
theorem _root_.solution : ∀ (B : Type) [CommRing B] (T : Type) [CommRing T] (π : B) (g : B →+* T),
    IsCompl π g → π ∈ nonZeroDivisors B → g π ∈ nonZeroDivisors T := by
  intro B _ T _ π g hC hπ
  exact nonZeroDivisor_of_dense_of_strict π g hC.compl.toIsHausdorff hC.surj hC.inj hπ
end GlobalTheory.CompanionTheory.ComplReg
