-- Prove2me | solution 1 for GlobalTheory.T.newform_multiplicity_one_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:13:00.298615+00:00
-- url     : https://prove2.me/submissions/e629c3a2-1f4d-4b5f-a56a-1054deea5781

import Mathlib
import Definitions.hex_2a.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramified
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOneUnramifiedStatement
import Theorems.hex_09.hex_b5.Thm_GlobalTheory_CompanionTheory_SphericalVector_m0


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
theorem _root_.solution : Ad3.R.A2 → Ad3.R.C1 → Ad3.R.M0 := by
  first | exact @GlobalTheory.CompanionTheory.SphericalVector.m0 | exact GlobalTheory.CompanionTheory.SphericalVector.m0 | (intros; apply GlobalTheory.CompanionTheory.SphericalVector.m0 <;> assumption)
end _root_.GlobalTheory.T
