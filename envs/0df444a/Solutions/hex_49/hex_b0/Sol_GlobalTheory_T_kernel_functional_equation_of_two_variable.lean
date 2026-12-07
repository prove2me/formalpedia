-- Prove2me | solution 1 for GlobalTheory.T.kernel_functional_equation_of_two_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:18.786277+00:00
-- url     : https://prove2.me/submissions/1ace8f05-395b-44ef-81e0-efe8b551a006

import Mathlib
import Definitions.hex_81.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_df.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariableStatement
import Theorems.hex_18.hex_c5.Thm_GlobalTheory_CompanionTheory_RSKernel_kernel_local_functional_equation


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
theorem _root_.solution : Ad3.R.A7 → Ad3.R.A8 := by
  first | exact @GlobalTheory.CompanionTheory.RSKernel.kernel_local_functional_equation | exact GlobalTheory.CompanionTheory.RSKernel.kernel_local_functional_equation | (intros; apply GlobalTheory.CompanionTheory.RSKernel.kernel_local_functional_equation <;> assumption)
end _root_.GlobalTheory.T
