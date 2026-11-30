-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.twisted_inverse_row_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:43.115939+00:00
-- url     : https://prove2.me/submissions/7a38fb7a-9c02-405d-b267-4d6ae399c88e

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sum
import Theorems.hex_1c.hex_30.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_X
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
import Theorems.hex_5e.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_inv_general
import Theorems.hex_21.hex_72.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_entry_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (a : ℤ) (b : Fin k) :
    InWj w (yg p n' O n' g a b) 0 := by
  unfold yg
  rw [sigmaMatrix_inv_general hg]
  exact inWj_sum _ _ fun c _ => inWPow_zero_mul (inWj_X _) (sigmaMatrix_entry_integral w _ _ _ _)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
