-- Prove2me | solution 1 for GlobalTheory.T.local_matrix_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:45:57.81619+00:00
-- url     : https://prove2.me/submissions/697e3d71-31bb-40ec-a742-5fbd0431f57e

import Mathlib
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegral
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_cc.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegralStatement
import Theorems.hex_39.hex_29.Thm_GlobalTheory_CompanionTheory_Gunr_locMat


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
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.LocMat := by
  first | exact @GlobalTheory.CompanionTheory.Gunr.locMat | exact GlobalTheory.CompanionTheory.Gunr.locMat | (intros; apply GlobalTheory.CompanionTheory.Gunr.locMat <;> assumption)
end _root_.GlobalTheory.T
