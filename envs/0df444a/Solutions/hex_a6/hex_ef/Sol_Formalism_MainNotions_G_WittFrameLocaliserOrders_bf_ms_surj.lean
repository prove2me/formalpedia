-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_ms_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:06:17.987771+00:00
-- url     : https://prove2.me/submissions/4c0bdcc3-cd47-4663-a15d-7fadd9f0fb0e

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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable (T : Finset ℕ) (r u t : ℕ)
variable {T r u t}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {s : ℕ} (hs : s ∈ bf_MS T r u t) : ∃ a, a < (bf_MS T r u t).card ∧ bf_ms T r u t a = s := by
  have : s ∈ Set.range ((bf_MS T r u t).orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hs
  obtain ⟨a, ha⟩ := this
  exact ⟨a.val, a.2, by unfold bf_ms; rw [dif_pos a.2]; exact ha⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
