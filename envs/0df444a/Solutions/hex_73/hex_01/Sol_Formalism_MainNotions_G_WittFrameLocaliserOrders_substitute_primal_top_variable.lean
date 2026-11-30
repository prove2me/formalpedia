-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.substitute_primal_top_variable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:14:39.901049+00:00
-- url     : https://prove2.me/submissions/b23962d7-0b2d-44ee-882b-1684fe163fc0

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_2f.hex_a6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_even
import Theorems.hex_18.hex_c7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_xg
import Theorems.hex_c6.hex_68.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_normal_variable_iff_even_index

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (hn : Even n') (a : ℤ)
    (ha : Even a) (i : Fin r) : subst p n' O w n' r g (xg p n' O n' g a (Fin.castLE hrk i)) =
      X (posOf n' a, Fin.castLE hrk i) := by
  rw [subst_xg w r hg hn a ha]
  unfold newVar
  rw [if_neg ((normal_variable_iff_even_index ((posOf_even hn a).2 ha) (Fin.castLE hrk i)).not.mpr (Nat.not_le.mpr i.isLt))]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
