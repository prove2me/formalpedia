-- Prove2me | solution 1 for GlobalTheory.Harm.eval_xForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:33:29.494977+00:00
-- url     : https://prove2.me/submissions/635f3c81-aa14-4386-9a25-5add47ad10dc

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
variable [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution (z : Var T p q κ → R) (t : T) (a : Fin p) (ε : κ → R) :
    eval z (xForm t a ε) = ε ⬝ᵥ fun k => z (xVar t a k) := by
  simp [xForm_apply, dotProduct]
end GlobalTheory.Harm
