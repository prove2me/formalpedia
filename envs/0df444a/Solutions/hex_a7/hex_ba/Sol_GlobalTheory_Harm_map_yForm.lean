-- Prove2me | solution 1 for GlobalTheory.Harm.map_yForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:56.612799+00:00
-- url     : https://prove2.me/submissions/63988c81-891c-4f05-9e45-de29f918d2d8

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_2e.hex_e7.Thm_GlobalTheory_Harm_map_rowForm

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
theorem _root_.solution (f : R →+* S) (t : T) (b : Fin q) (φ : κ → R) :
    MvPolynomial.map f (yForm t b φ : Poly R T p q κ) = yForm t b (f ∘ φ) := map_rowForm _ _ _ _
end GlobalTheory.Harm
