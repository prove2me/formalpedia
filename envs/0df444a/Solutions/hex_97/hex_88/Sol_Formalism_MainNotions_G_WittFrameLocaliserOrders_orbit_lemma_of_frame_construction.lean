-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.orbit_lemma_of_frame_construction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:27:42.622295+00:00
-- url     : https://prove2.me/submissions/abdb3fe4-e9df-427a-aa69-92a601878817

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_4d.hex_0d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_good_orbits_of_frames
import Theorems.hex_6a.hex_16.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_restOrbit_of_frames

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hR : bd_RestFrames D) : GoodOrbitPositions D :=
  good_orbits_of_frames D (bd_restOrbit_of_frames D hR)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
