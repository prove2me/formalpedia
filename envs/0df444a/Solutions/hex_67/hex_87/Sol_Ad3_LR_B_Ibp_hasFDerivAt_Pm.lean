-- Prove2me | solution 1 for Ad3.LR.B.Ibp.hasFDerivAt_Pm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:59.730109+00:00
-- url     : https://prove2.me/submissions/c63c8d44-3382-42ea-a954-c85cb218a33f

import Definitions.hex_cd.hex_6f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_Bounds
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Theorems.hex_ae.hex_c7.Thm_Ad3_LR_B_Ibp_Pm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3 Ad3.LR Ad3.LR.B
open Ad3.LR.B.Ibp
namespace Ad3.LR.B.Ibp
theorem _root_.solution (h : M22) (x : Fin 2 → ℝ) :
    HasFDerivAt (Pm h) (LinearMap.toContinuousLinearMap (Lh h)) x := by
  rw [Pm_eq]
  exact (LinearMap.toContinuousLinearMap (Lh h)).hasFDerivAt.const_add _
end Ad3.LR.B.Ibp
