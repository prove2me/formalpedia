-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.cay_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:10:37.204151+00:00
-- url     : https://prove2.me/submissions/4abac51d-d7b4-4bab-b085-fbf86afde344

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_ef.hex_a9.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_NormOne
import Theorems.hex_66.hex_38.Thm_Formalism_L2_PairingIndexBounds_Eq_J_one_sub_ne
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Polynomial
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
variable {E : Type} [Field E] [CharZero E] [StarRing E]
namespace Formalism.L2.PairingIndexBounds.Eq.J
theorem _root_.solution (s : E) (hs : star s = -s) (hs0 : s ≠ 0) : Function.Injective (cay s) := by
  intro t u h
  unfold cay at h
  rw [div_eq_div_iff (one_sub_ne s hs t) (one_sub_ne s hs u)] at h
  have h2 : (2 : E) * s * ((t : E) - u) = 0 := by linear_combination h
  have h3 : (t : E) - u = 0 := by
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact absurd h4 (mul_ne_zero two_ne_zero hs0)
    · exact h4
  exact_mod_cast sub_eq_zero.mp h3
end Formalism.L2.PairingIndexBounds.Eq.J
