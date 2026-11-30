-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.pairing_matrix_supported_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:09:28.555195+00:00
-- url     : https://prove2.me/submissions/573a0470-53cf-4036-9d89-e1f1ea679394

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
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
theorem _root_.solution (Fr : Frames n' r) (hrk : r ≤ k) (hn : Even n') (s : ℤ) (hA : RowsEvenTopsBefore Fr s) (l i : Fin r) :
    topPairingMatrix p O Fr hrk s l i ∈ supported O {v : TV n' k | IsT r v} :=
  row_power_mem_supported Fr hrk s {v : TV n' k | IsT r v} (fun l i => (show IsT r (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) from
    ⟨(posOf_even hn _).2 (hA l.val l.isLt).1, i.isLt⟩)) l i
end Formalism.MainNotions.G.WittFrameLocaliserOrders
