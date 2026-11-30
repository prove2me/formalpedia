-- Prove2me | solution 1 for GlobalTheory.Harm.covecAct_dotProduct_vecAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:34:21.889133+00:00
-- url     : https://prove2.me/submissions/d38a3598-7a44-4588-9fd3-9828bc9ce827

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
variable [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.Harm
theorem _root_.solution (g : GL κ R) (ε φ : κ → R) :
    covecAct g ε ⬝ᵥ vecAct g φ = ε ⬝ᵥ φ := by
  rw [covecAct, vecAct, dotProduct_mulVec, vecMul_vecMul, Units.inv_mul, vecMul_one]
end GlobalTheory.Harm
