-- Prove2me | solution 1 for GlobalTheory.T.unfolding_integral_bottom_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:18:57.604277+00:00
-- url     : https://prove2.me/submissions/a2cf0383-7db3-4cb2-b935-eec0e6bc37c9

import Mathlib
import Definitions.hex_a3.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRow
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_33.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnfoldingIntegralBottomRowStatement
import Theorems.hex_b8.hex_60.Thm_GlobalTheory_CompanionTheory_RankinUnfold_complex_unfold_of_nonneg_unfold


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
theorem _root_.solution : Ad3.R.G2b → Ad3.R.G2c := by
  first | exact @GlobalTheory.CompanionTheory.RankinUnfold.complex_unfold_of_nonneg_unfold | exact GlobalTheory.CompanionTheory.RankinUnfold.complex_unfold_of_nonneg_unfold | (intros; apply GlobalTheory.CompanionTheory.RankinUnfold.complex_unfold_of_nonneg_unfold <;> assumption)
end _root_.GlobalTheory.T
