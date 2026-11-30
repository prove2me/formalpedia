-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:26.72805+00:00
-- url     : https://prove2.me/submissions/c5643dc2-6c76-4328-811b-e01a7afe44c9

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {O : Type} [CommRing O] [IsDomain O] {n' r k : ℕ} (w : O) (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {E E' : ℕ} (h : E' ≤ E) {P : MvPolynomial (TV n' k) (KK O)} (hP : P ∈ uniformiserOrderFiltration w Fr E) :
    P ∈ uniformiserOrderFiltration w Fr E' := by
  refine AddSubmonoid.closure_mono ?_ hP
  rintro _ ⟨e, nu, H, hE, hr⟩
  exact ⟨e, nu, H, le_trans h hE, hr⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
