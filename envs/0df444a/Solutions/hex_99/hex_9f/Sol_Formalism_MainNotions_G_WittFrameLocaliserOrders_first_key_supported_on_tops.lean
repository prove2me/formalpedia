-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.first_key_supported_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:40.257648+00:00
-- url     : https://prove2.me/submissions/e8b68745-7e84-48d2-aeee-88d3a39da5c1

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_d4.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_det_mem_subalgebra_alt
import Theorems.hex_04.hex_7e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_keyMatrix_mem_subalgebra
import Theorems.hex_20.hex_bc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_of_supported
import Theorems.hex_c7.hex_aa.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twisted_row_supported_on_tops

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
theorem _root_.solution (Fr : Frames n' r) (hrk : r ≤ k) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ)
    (hs : posOf n' s ∈ Fr.TT) (hA : RowsEvenTopsBefore Fr s) (c : Fin k) : OnTops Fr (firstKeyMinor p O Fr hrk g s c) :=
  onTops_of_supported Fr (det_mem_subalgebra_alt _ _ (keyMatrix_mem_subalgebra _ r _ _ _ _ (fun _ => twisted_row_supported_on_tops Fr g s hs _) (twisted_row_supported_on_tops Fr g s hs _)
    (fun l _ => Subalgebra.pow_mem _ (twisted_row_supported_on_tops Fr g _ (hA l.val l.isLt).2.1 _) _)
    (fun l => Subalgebra.pow_mem _ (twisted_row_supported_on_tops Fr g _ (hA l.val l.isLt).2.1 _) _)))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
