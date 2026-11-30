-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:53:03.036723+00:00
-- url     : https://prove2.me/submissions/29711f59-b385-4ee4-822a-47b457b5e3e8

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_ea.hex_2c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_mul_add_le_of_succ_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) {c c' : ℕ} (h1 : 1 ≤ c) (h2 : c' ≤ 6 * r + 1) (he : Even c)
    (he' : Even c') (hlt : c < c') : bf_tp TT u b c < bf_tp TT u b c' := by
  have a := (bf_tp_spec TT r u h h1 (by omega) he).1.2.1
  have a' := (bf_tp_spec TT r u h (by omega) h2 he').1.1
  have := mul_add_le_of_succ_le (show c + 1 ≤ c' from hlt) u
  linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
