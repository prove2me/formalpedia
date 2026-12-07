-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegral.continuous_ee
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:23.989663+00:00
-- url     : https://prove2.me/submissions/f35e6198-43a6-4a15-ad01-261518e9bfa6

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts
import Theorems.hex_ee.hex_31.Thm_GlobalTheory_CompanionTheory_HalfIntegral_hasDerivAt_ee

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S MeasureTheory Complex Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral
namespace GlobalTheory.CompanionTheory.HalfIntegral
theorem _root_.solution (ξ : ℝ) : Continuous fun t : ℝ => ee (-(ξ * t)) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ee ξ t).continuousAt
end GlobalTheory.CompanionTheory.HalfIntegral
