-- Prove2me | solution 1 for GlobalTheory.Harm.ringHom_yMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:01:52.945412+00:00
-- url     : https://prove2.me/submissions/9bddec55-78ec-491b-a797-d8cdd8bf7c96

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
theorem _root_.solution [Fintype κ'] (F : Poly R T p q κ →+* Poly S T p q κ') (t : T) (i : Fin q)
    (φ : Fin q → κ → R) (φ' : Fin q → κ' → S)
    (h : ∀ a b, F (yForm t a (φ b)) = yForm t a (φ' b)) : F (yMinor t i φ) = yMinor t i φ' := by
  rw [yMinor, RingHom.map_det]; congr 1; ext1 a b; exact h _ _
end GlobalTheory.Harm
