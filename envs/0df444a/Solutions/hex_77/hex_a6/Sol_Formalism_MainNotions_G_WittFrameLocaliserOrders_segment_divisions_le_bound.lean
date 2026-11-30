-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.segment_divisions_le_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:41.963937+00:00
-- url     : https://prove2.me/submissions/341f62c4-8a0e-4458-8b13-05350b90f098

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_8e.hex_41.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisions_le_total_budget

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
theorem _root_.solution {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k L₁ N₁ Q c' : ℕ)
    (hV : Fr.Valid L₁ N₁) (j : ℤ) :
    (Fr.letters j).card * ((2 * Q + 3) * c' + k * Q + c') + (c' * alphaMax p Fr k + 2 * c') ≤
      mStar p Fr k N₁ Q c' :=
  divisions_le_total_budget p Fr k N₁ Q c' _ (hV.2.2.2.2.2.2.2.1 j)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
