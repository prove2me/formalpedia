-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.true_coordinates_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:38.863022+00:00
-- url     : https://prove2.me/submissions/921833fe-559b-46f6-a00b-4623eb290db5

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sum
import Theorems.hex_10.hex_c2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_integral_constant_mem_order_zero
import Theorems.hex_5e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_pow
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
import Theorems.hex_cd.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod0
import Theorems.hex_80.hex_2c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_new_coordinate_integral
import Theorems.hex_fe.hex_1f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_true_coordinates_eq_sum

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
theorem _root_.solution (w : O) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (h : MvPolynomial (TV n' k) O) :
    InWj w (hTrue p n' O n' g h) 0 := by
  rw [true_coordinates_eq_sum]
  exact inWj_sum _ _ fun d _ => inWPow_zero_mul (integral_constant_mem_order_zero _) (inWj_prod0 _ _ fun i _ => inWPow_zero_pow (new_coordinate_integral w hg i) _)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
