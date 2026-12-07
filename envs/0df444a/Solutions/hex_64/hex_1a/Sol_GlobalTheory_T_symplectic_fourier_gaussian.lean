-- Prove2me | solution 1 for GlobalTheory.T.symplectic_fourier_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:46:16.414924+00:00
-- url     : https://prove2.me/submissions/e084ecd4-1db0-4cea-92a5-d3c6f7ec235c

import Mathlib
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_be.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussianStatement
import Theorems.hex_5c.hex_20.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_fourier_gaussian_of_basic_facts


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.FT := by
  first | exact @GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_gaussian_of_basic_facts | exact GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_gaussian_of_basic_facts | (intros; apply GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_gaussian_of_basic_facts <;> assumption)
end _root_.GlobalTheory.T
