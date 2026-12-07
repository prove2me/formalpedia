-- Prove2me | solution 1 for GlobalTheory.T.fundamental_domain_invariance_of_description
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:23:42.70353+00:00
-- url     : https://prove2.me/submissions/81df5243-9bc2-41bc-8836-9edd0c41d8dc

import Mathlib
import Definitions.hex_01.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d4.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescriptionStatement
import Theorems.hex_5f.hex_bf.Thm_GlobalTheory_CompanionTheory_RSGlobal_setup_of_ideleDomain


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
theorem _root_.solution : Ad3.R.D0 → Ad3.R.G0 := by
  first | exact @GlobalTheory.CompanionTheory.RSGlobal.setup_of_ideleDomain | exact GlobalTheory.CompanionTheory.RSGlobal.setup_of_ideleDomain | (intros; apply GlobalTheory.CompanionTheory.RSGlobal.setup_of_ideleDomain <;> assumption)
end _root_.GlobalTheory.T
