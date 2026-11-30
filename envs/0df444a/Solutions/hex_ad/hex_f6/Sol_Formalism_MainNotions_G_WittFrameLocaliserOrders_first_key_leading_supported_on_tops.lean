-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.first_key_leading_supported_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:28.9175+00:00
-- url     : https://prove2.me/submissions/2de13e4d-eb8a-4762-9578-ec87110b1337

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_d4.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_det_mem_subalgebra_alt
import Theorems.hex_17.hex_bb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_map_supported_fraction_field
import Theorems.hex_20.hex_bc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_of_supported
import Theorems.hex_55.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_row_power_supported_on_tops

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
theorem _root_.solution (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ)
    (hs : posOf n' s ∈ Fr.TT) (hA : RowsEvenTopsBefore Fr s) (c : Fin k) : OnTops Fr (firstKeyLeading p w Fr hrk s c) :=
  onTops_of_supported Fr (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (map_supported_fraction_field _ _
    (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
      (X_mem_supported.mpr hs)) (det_mem_subalgebra_alt _ _ (row_power_supported_on_tops Fr hrk s hA)))))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
