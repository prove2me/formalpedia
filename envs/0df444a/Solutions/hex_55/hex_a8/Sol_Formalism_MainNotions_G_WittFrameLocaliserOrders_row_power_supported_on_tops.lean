-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.row_power_supported_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:26:08.228054+00:00
-- url     : https://prove2.me/submissions/396b5450-2a0d-46bc-8ca2-de5e9940c85e

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_1b.hex_41.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_row_power_mem_supported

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ) (hA : RowsEvenTopsBefore Fr s) (l i : Fin r) :
    topPairingMatrix p O Fr hrk s l i ∈ supported O {v : TV n' k | v.1 ∈ Fr.TT} :=
  row_power_mem_supported Fr hrk s {v : TV n' k | v.1 ∈ Fr.TT} (fun l _ => (hA l.val l.isLt).2.1) l i
end Formalism.MainNotions.G.WittFrameLocaliserOrders
