-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.order_filtration_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:53:37.874447+00:00
-- url     : https://prove2.me/submissions/eb90e851-ce6d-49bf-b6b7-cde0980af23f

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_dd.hex_c4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_graded_order_mul_mem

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
variable {O : Type} [CommRing O] [IsDomain O] {n' r k : ℕ} (w : O) (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {E1 E2 : ℕ} {P1 P2 : MvPolynomial (TV n' k) (KK O)} (h1 : P1 ∈ uniformiserOrderFiltration w Fr E1)
    (h2 : P2 ∈ uniformiserOrderFiltration w Fr E2) : P1 * P2 ∈ uniformiserOrderFiltration w Fr (E1 + E2) := by
  have h := AddSubmonoid.mul_mem_mul h1 h2
  unfold uniformiserOrderFiltration at h
  rw [AddSubmonoid.closure_mul_closure] at h
  refine AddSubmonoid.closure_mono ?_ h
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact graded_order_mul_mem w Fr ha hb
end Formalism.MainNotions.G.WittFrameLocaliserOrders
