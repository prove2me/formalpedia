-- Prove2me | solution 1 for GlobalTheory.Harm.linearIndependent_baseVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:33:33.636573+00:00
-- url     : https://prove2.me/submissions/0e61599b-fd92-4873-b9d3-5be5d7a52988

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan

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
namespace GlobalTheory.Harm
theorem _root_.solution (h : p + q ≤ n) : LinearIndependent R (baseVec R h) := by
  have := (Pi.basisFun R (Fin n)).linearIndependent.comp _
    (Fin.rev_injective.comp (Fin.castLE_injective (by omega : q ≤ n)))
  convert this using 1; ext1 a; simp [baseVec]
end GlobalTheory.Harm
