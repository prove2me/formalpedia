-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntegral.kernel_fourier_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:34:42.429066+00:00
-- url     : https://prove2.me/submissions/91b06be3-54bc-4783-9818-51c25ceda5ed

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts
import Theorems.hex_c2.hex_5f.Thm_GlobalTheory_CompanionTheory_HalfIntegral_Phi_ibp
import Theorems.hex_a3.hex_d8.Thm_GlobalTheory_CompanionTheory_HalfIntegral_Phi_zero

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
theorem _root_.solution : W0 → W1 := fun _ α β h =>
  ⟨fun ξ => Phi_ibp α β h ξ, Phi_zero α β h⟩
end GlobalTheory.CompanionTheory.HalfIntegral
