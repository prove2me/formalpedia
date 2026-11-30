-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:47:23.993954+00:00
-- url     : https://prove2.me/submissions/0a9183cb-7ff8-4d15-bc57-020e3bc81ed4

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_30.hex_6b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_neg
import Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sum
import Theorems.hex_cd.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod0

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
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ (KK O))) (h : ∀ i j, InWj w (M i j) 0) :
    InWj w M.det 0 := by
  rw [Matrix.det_apply]
  refine inWj_sum _ _ fun s _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · rw [hs, one_smul]; exact inWj_prod0 _ _ fun i _ => h _ _
  · rw [hs, Units.neg_smul, one_smul]; exact inWj_neg (inWj_prod0 _ _ fun i _ => h _ _)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
