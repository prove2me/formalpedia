-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.local_relation_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:35.767169+00:00
-- url     : https://prove2.me/submissions/384934d7-2395-464b-89e0-2432a5aab533

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_87.hex_57.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sub
import Theorems.hex_5e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_pow
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
import Theorems.hex_cd.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod0
import Theorems.hex_09.hex_43.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_column_minor_integral
import Theorems.hex_63.hex_65.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_determinant_integral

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
variable {r : ℕ} (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (g : Matrix (Fin k) (Fin k) (WF p n')) : InWj w (Rloc p n' O Fr g) 0 := by
  unfold Rloc
  exact inWPow_zero_mul (frame_determinant_integral Fr w g 0) (inWj_prod0 _ _ fun I _ =>
    inWj_sub (inWj_prod0 _ _ fun j _ => inWPow_zero_pow (frame_determinant_integral Fr w g j) _)
      (inWj_prod0 _ _ fun j _ => inWPow_zero_pow (column_minor_integral Fr w g j I) _))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
