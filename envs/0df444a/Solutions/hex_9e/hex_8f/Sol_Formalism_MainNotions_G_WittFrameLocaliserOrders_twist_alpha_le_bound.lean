-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.twist_alpha_le_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:39.612361+00:00
-- url     : https://prove2.me/submissions/06ab4ec7-d167-4bbd-a9b0-f2b4d6604e49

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (k Q : ℕ) (hT : TwistBound p Fr Q) (j : ℤ) :
    alpha p Fr k j ≤ 1 + r * k * Q := by
  unfold alpha
  have h1 : Qj Fr p j - 1 ≤ Q := le_trans (Nat.sub_le _ _) (hT.1 j)
  have h2 : r * (k - r) * (Qj Fr p j - 1) ≤ r * k * Q :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) h1
  have h3 : (if j = 0 then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
