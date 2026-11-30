-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentCoordinateMap_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:59.87787+00:00
-- url     : https://prove2.me/submissions/4e135fc6-2db0-4af7-9655-25e2f808cefa

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_f8.hex_c3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurent_coordinate_embedding_injective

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (x : GLLaurent R0 n) : (laurentRingMap R0 n x).coeff.support = x.coeff.support := by
  ext z
  rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff]
  unfold laurentRingMap
  rw [AddMonoidAlgebra.coeff_mapRingHom]
  exact map_ne_zero_iff _ (laurent_coordinate_embedding_injective R0 n)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
