-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_position_injective_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:14.104924+00:00
-- url     : https://prove2.me/submissions/8167db7f-0071-4c3c-a82f-c47146ae54c8

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_21.hex_84.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val_eq_emod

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
theorem _root_.solution (n' : ℕ) [NeZero n'] (c x y : ℤ) (hx : c ≤ x ∧ x < c + n') (hy : c ≤ y ∧ y < c + n')
    (h : posOf n' x = posOf n' y) : x = y := by
  have h1 : x % (n' : ℤ) = y % (n' : ℤ) := by rw [← posOf_val_eq_emod, ← posOf_val_eq_emod, h]
  have h2 : (n' : ℤ) ∣ x - y := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h1)
  have h3 : |x - y| < (n' : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  have h4 := Int.eq_zero_of_abs_lt_dvd h2 h3
  omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
