-- Prove2me | solution 1 for GlobalTheory.T.newform_lift_cusp_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:43:47.519523+00:00
-- url     : https://prove2.me/submissions/e467aefc-6015-436d-a8ff-f8b836144f51

import Mathlib
import Definitions.hex_51.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspForm
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_88.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspFormStatement
import Theorems.hex_81.hex_c0.Thm_GlobalTheory_CompanionTheory_LiftCusp_lift_cuspidal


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
theorem _root_.solution : Ad3.R.B0 → Ad3.R.ConstantTermVanishingAlt := by
  first | exact @GlobalTheory.CompanionTheory.LiftCusp.lift_cuspidal | exact GlobalTheory.CompanionTheory.LiftCusp.lift_cuspidal | (intros; apply GlobalTheory.CompanionTheory.LiftCusp.lift_cuspidal <;> assumption)
end _root_.GlobalTheory.T
