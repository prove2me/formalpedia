-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.keys_vanish_modulo_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:01:13.852357+00:00
-- url     : https://prove2.me/submissions/56d867d6-38c7-4687-91e0-0ade561fa530

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_6a.hex_cc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keys_of_explicit_minors
import Theorems.hex_cf.hex_79.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_key_plane_order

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) : PointsLemma D := keys_of_explicit_minors D first_key_plane_order
end Formalism.MainNotions.G.WittFrameLocaliserOrders
