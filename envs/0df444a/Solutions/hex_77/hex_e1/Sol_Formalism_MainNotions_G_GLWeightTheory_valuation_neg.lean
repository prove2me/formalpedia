-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.valuation_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:53:31.285125+00:00
-- url     : https://prove2.me/submissions/d036d901-82ac-4e5f-bab9-43c0c6a02610

import Definitions.hex_b6.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FockLatticeFiniteSpanning
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Theorems.hex_9f.hex_f7.Thm_Formalism_MainNotions_G_GLWeightTheory_dvr_order_neg
import Theorems.hex_f1.hex_4a.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_eq_of_fraction
import Theorems.hex_e6.hex_9c.Thm_Formalism_MainNotions_G_GLWeightTheory_exists_fraction_of_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (p : ℕ) (x : KK O) : vK p (-x) = vK p x := by
  by_cases hx : x = 0
  · rw [hx, neg_zero]
  obtain ⟨a, b, ha, hb, hab⟩ := exists_fraction_of_ne_zero x hx
  rw [valuation_eq_of_fraction p x a b ha hb hab,
    valuation_eq_of_fraction p (-x) (-a) b (neg_ne_zero.2 ha) hb (by rw [map_neg, ← hab]; ring), dvr_order_neg]
end Formalism.MainNotions.G.GLWeightTheory
