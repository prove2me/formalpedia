-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:34.519018+00:00
-- url     : https://prove2.me/submissions/394b2ee1-1cf8-4f79-a45a-9912f48fb2f5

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
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {P : MvPolynomial σ (KK O)} {i j : ℕ} (hij : j ≤ i) (hP : InWj w P i) : InWj w P j := fun m => by
  obtain ⟨a, ha⟩ := hP m
  refine ⟨w ^ (i - j) * a, ?_⟩
  rw [ha, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
