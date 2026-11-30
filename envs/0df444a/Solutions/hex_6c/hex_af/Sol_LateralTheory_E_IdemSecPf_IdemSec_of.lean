-- Prove2me | solution 1 for LateralTheory.E.IdemSecPf.IdemSec_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:33:56.297313+00:00
-- url     : https://prove2.me/submissions/9ab2d173-01af-4aa7-b507-b3f72dfb4774

import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_ad.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_IdemSecPf
import Theorems.hex_39.hex_85.Thm_LateralTheory_E_IdemSecPf_phi_injective
import Theorems.hex_ca.hex_0d.Thm_LateralTheory_E_IdemSecPf_phi_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.SysFMPf
open LateralTheory LateralTheory.E LateralTheory.E.IdemSecPf
namespace LateralTheory.E.IdemSecPf
theorem _root_.solution : LateralTheory.E.SysFMPfSys.IdemSec := by
  intro P _ _ W _ w
  exact ⟨phi_injective w, fun e he => phi_idem w e he⟩
end LateralTheory.E.IdemSecPf
