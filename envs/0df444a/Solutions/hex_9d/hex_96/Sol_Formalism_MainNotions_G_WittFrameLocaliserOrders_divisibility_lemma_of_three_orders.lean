-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.divisibility_lemma_of_three_orders
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:27:06.14844+00:00
-- url     : https://prove2.me/submissions/2e332a87-0f7a-4a2f-aa0d-70067ed22979

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_13.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_clean_symbol_order
import Theorems.hex_81.hex_52.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hasMultideg_iff_weighted_homog
import Theorems.hex_13.hex_0f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_weighted_component
import Theorems.hex_a1.hex_66.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_weighted_component
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_component_substitute_comm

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : SymbolOrderGeLevel D) (h2 : RawSymbolOrderRemaining D) (h3 : OrderClaimRemaining D) :
    Conclusion4 D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV Q hQ g hg c' o d n τ hτ
  obtain ⟨F0, hA, hT, hW, hG⟩ := clean_symbol_order D h1 h2 h3 p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg c' o n τ
    (fun i => ⟨(hτ i).1, (hτ i).2.1, (hτ i).2.2.1⟩)
  refine ⟨weightedHomogeneousComponent (coordinatePositionWeight n' k) d F0,
    (integral_iff_order_zero S.w _).2 (inWPow_weighted_component d ((integral_iff_order_zero S.w _).1 hA)), onTops_weighted_component Fr d hT,
    (hasMultideg_iff_weighted_homog _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _), ?_, ?_⟩
  · have hs : HasMultideg (∑ i, (τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * Q + 3) * c') c') d :=
      Submodule.sum_mem _ (fun i _ => (hτ i).2.2.2.1)
    have hs' := ((hasMultideg_iff_weighted_homog _ _).1 hs).weightedHomogeneousComponent_same
    have := inWPow_weighted_component d hW
    rw [map_sub, weighted_component_substitute_comm, hs'] at this
    exact this
  · intro g' hg' hne
    have := inWPow_weighted_component d (hG g' hg' hne)
    show InWj S.w (subst p n' O S.w n' r g' _) _
    rw [← weighted_component_substitute_comm]
    exact this
end Formalism.MainNotions.G.WittFrameLocaliserOrders
