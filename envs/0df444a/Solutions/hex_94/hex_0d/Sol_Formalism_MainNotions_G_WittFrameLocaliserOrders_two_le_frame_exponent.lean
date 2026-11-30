-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.two_le_frame_exponent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:47.038946+00:00
-- url     : https://prove2.me/submissions/6d2f635c-5e17-405c-b013-c812ac6e0ab2

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_02.hex_42.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_first_entry_le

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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) {p : ℕ} (hp : 2 ≤ p) (j : ℤ) : 2 ≤ Qj Fr p j := by
  have h1 := frame_first_entry_le hV (j + 1) (r - 1) (by omega)
  obtain ⟨_, _, _, hnext, _⟩ := hV
  have h2 := hnext j
  have h3 : (zF Fr (j + 1) - zF Fr j).toNat ≠ 0 := by
    unfold zF; omega
  unfold Qj
  exact le_trans hp (Nat.le_self_pow h3 p)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
