-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_of_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:36:49.980152+00:00
-- url     : https://prove2.me/submissions/ddf3b6b4-2b0c-4337-93ed-94464969e095

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_7b.hex_db.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_map_of_inWj0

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) (Fr : Frames n' r)
local notation "PP" => MvPolynomial (TV n' k) (KK O)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {P : PP} (h0 : InWj w P 0) (hP : P ∈ supported (KK O) (bc_St Fr k)) : bc_IT Fr P := by
  obtain ⟨h, rfl, hv⟩ := exists_map_of_inWj0 h0
  rw [mem_supported] at hP
  exact ⟨h, fun v hv' => (hP (Finset.mem_coe.2 (hv hv'))).1, fun v hv' => (hP (Finset.mem_coe.2 (hv hv'))).2, rfl⟩
end Formalism.MainNotions.G.WittFrameLocaliserOrders
