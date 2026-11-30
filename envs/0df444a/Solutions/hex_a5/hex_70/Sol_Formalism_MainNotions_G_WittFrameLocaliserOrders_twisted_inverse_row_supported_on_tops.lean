-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.twisted_inverse_row_supported_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:44.147997+00:00
-- url     : https://prove2.me/submissions/732d28d5-1844-4718-afcd-1c466c23efd1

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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Fr : Frames n' r) (g : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) (ha : posOf n' a ∈ Fr.TT)
    (b : Fin k) : yg p n' O n' g a b ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} :=
  Subalgebra.sum_mem _ fun _ _ => Subalgebra.mul_mem _ (X_mem_supported.mpr ha) (Subalgebra.algebraMap_mem _ _)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
