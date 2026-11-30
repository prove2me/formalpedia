-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:52.222747+00:00
-- url     : https://prove2.me/submissions/912aeb97-460a-444f-a73e-0c01ac57082d

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_add
import Theorems.hex_30.hex_6b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_neg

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
theorem _root_.solution {P Q : MvPolynomial σ (KK O)} {j : ℕ} (hP : InWj w P j) (hQ : InWj w Q j) :
    InWj w (P - Q) j := by
  rw [sub_eq_add_neg]; exact inWj_add hP (inWj_neg hQ)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
