-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.position_of_even_is_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:14:05.466218+00:00
-- url     : https://prove2.me/submissions/046161fd-1771-4d2e-9322-803906c63017

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_6c.hex_cf.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_position_val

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
variable {n' : ℕ} [NeZero n']
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hn : Even n') {a : ℤ} (ha : Even a) : Even (posOf n' a).val := by
  have h : Even ((posOf n' a).val : ℤ) := by
    rw [residue_position_val, Int.emod_def]
    exact ha.sub (((Int.even_coe_nat n').mpr hn).mul_right _)
  exact (Int.even_coe_nat _).mp h
end Formalism.MainNotions.G.WittFrameLocaliserOrders
