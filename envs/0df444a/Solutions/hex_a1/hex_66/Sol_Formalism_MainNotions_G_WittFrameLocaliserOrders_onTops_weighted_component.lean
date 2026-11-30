-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.onTops_weighted_component
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:34.363667+00:00
-- url     : https://prove2.me/submissions/9a7d18aa-0d6c-4488-8378-52ff595ad9d2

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
variable {n' k : ℕ}
variable {O : Type} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {r : ℕ} (Fr : Frames n' r) (d : Fin n' → ℕ) {P : MvPolynomial (TV n' k) (KK O)}
    (hP : OnTops Fr P) : OnTops Fr (weightedHomogeneousComponent (coordinatePositionWeight n' k) d P) := by
  intro v hv
  obtain ⟨m, hm, hvm⟩ := (mem_vars v).1 hv
  refine hP v ((mem_vars v).2 ⟨m, ?_, hvm⟩)
  rw [mem_support_iff] at hm ⊢
  rw [coeff_weightedHomogeneousComponent] at hm
  split_ifs at hm
  · exact hm
  · exact absurd rfl hm
end Formalism.MainNotions.G.WittFrameLocaliserOrders
