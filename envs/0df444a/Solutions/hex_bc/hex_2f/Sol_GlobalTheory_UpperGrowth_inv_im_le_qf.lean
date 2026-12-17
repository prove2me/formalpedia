-- Prove2me | solution 1 for GlobalTheory.UpperGrowth.inv_im_le_qf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:30:57.492483+00:00
-- url     : https://prove2.me/submissions/66495a32-50d2-4e76-b24f-9651fe611354

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory GlobalTheory.UpperGrowth
open Complex
namespace GlobalTheory.UpperGrowth
theorem _root_.solution {w : ℂ} (hw : 0 < w.im) : 1 / w.im ≤ qf w := by
  unfold qf
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖w‖]) hw.le
end GlobalTheory.UpperGrowth
