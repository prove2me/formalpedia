-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_ms_next
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:33.745214+00:00
-- url     : https://prove2.me/submissions/f573d42a-2905-454c-b88c-8819133dcbe3

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_d8.hex_9a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_le
import Theorems.hex_a6.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_ms_surj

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
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {a s : ℕ} (ha : a < (bf_MS T r u t).card) (hs : s ∈ bf_MS T r u t)
    (hlt : bf_ms T r u t a < s) : a + 1 < (bf_MS T r u t).card ∧ bf_ms T r u t (a + 1) ≤ s := by
  obtain ⟨a'', h1, rfl⟩ := bf_ms_surj hs
  have h2 : a < a'' := by
    by_contra hc
    have := bf_ms_le (not_lt.1 hc) ha
    omega
  exact ⟨by omega, bf_ms_le (by omega) h1⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
