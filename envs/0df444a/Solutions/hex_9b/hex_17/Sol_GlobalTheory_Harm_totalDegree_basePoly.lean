-- Prove2me | solution 1 for GlobalTheory.Harm.totalDegree_basePoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:00:42.541952+00:00
-- url     : https://prove2.me/submissions/f522b06a-5388-499b-a72c-0406b6f2a428

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_Harm_minorProd_isHomogeneous
import Theorems.hex_b2.hex_50.Thm_GlobalTheory_Harm_basePoly_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype T]
variable (h : p + q ≤ n) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
namespace GlobalTheory.Harm
theorem _root_.solution [Nontrivial R] :
    (basePoly R h c c').totalDegree = typeDegree c c' :=
  (minorProd_isHomogeneous c c' _ _).totalDegree (basePoly_ne_zero h c c')
end GlobalTheory.Harm
