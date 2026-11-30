-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.hasMultideg_iff_weighted_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:55.121374+00:00
-- url     : https://prove2.me/submissions/c0597897-209b-4c08-ab98-94316f694627

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_fd.hex_f4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weight_eq_multidegree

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R : Type*} [CommRing R] (F : MvPolynomial (TV n' k) R) (d : Fin n' → ℕ) :
    HasMultideg F d ↔ IsWeightedHomogeneous (coordinatePositionWeight n' k) F d := by
  unfold HasMultideg Pol
  rw [mem_restrictSupport_iff]
  constructor
  · intro h m hm
    have h' : ∀ i, multideg m i = d i := h (Finset.mem_coe.2 (mem_support_iff.2 hm))
    funext i; rw [weight_eq_multidegree]; exact h' i
  · intro h m hm
    show ∀ i, multideg m i = d i
    intro i
    have := h (mem_support_iff.1 (Finset.mem_coe.1 hm))
    rw [← weight_eq_multidegree, this]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
