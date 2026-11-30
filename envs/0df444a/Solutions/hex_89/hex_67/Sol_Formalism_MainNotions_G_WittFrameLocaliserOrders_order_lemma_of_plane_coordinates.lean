-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.order_lemma_of_plane_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:07.465163+00:00
-- url     : https://prove2.me/submissions/86efab1c-1164-4c7c-a06e-eaee39928ef6

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_9d.hex_96.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_lemma_of_three_orders
import Theorems.hex_0f.hex_39.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_symbol_order_ge_level
import Theorems.hex_37.hex_86.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_raw_term_order_ge_off_plane
import Theorems.hex_0e.hex_78.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_claim_of_residue_form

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hL1 : Conclusion1 D) (hT : RawTermOnTops D) (hC : DifferenceClaimInCoordinates D) : Conclusion4 D :=
  divisibility_lemma_of_three_orders D (symbol_order_ge_level D) (raw_term_order_ge_off_plane D hL1 hT) (order_claim_of_residue_form D hC)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
