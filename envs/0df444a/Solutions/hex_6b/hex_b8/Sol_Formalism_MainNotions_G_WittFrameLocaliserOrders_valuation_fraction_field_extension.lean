-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.valuation_fraction_field_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:32.034328+00:00
-- url     : https://prove2.me/submissions/f9f13169-f44e-4066-97b2-69900055e020

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_b7.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentCoordinateMap_support
import Theorems.hex_37.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentRingMap_injective
import Theorems.hex_02.hex_57.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twist_substitution_natural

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
theorem _root_.solution : IntegralToFieldBaseChange := by
  intro R0 _ _ ι _ LL n _ S G
  unfold valS sDegs
  rw [twist_substitution_natural, MvPolynomial.support_map_of_injective _ (laurentRingMap_injective R0 n)]
  congr 1
  refine Finset.biUnion_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_map, laurentCoordinateMap_support]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
