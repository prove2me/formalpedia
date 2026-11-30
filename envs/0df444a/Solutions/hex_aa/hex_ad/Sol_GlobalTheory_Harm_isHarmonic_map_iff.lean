-- Prove2me | solution 1 for GlobalTheory.Harm.isHarmonic_map_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:25:05.010201+00:00
-- url     : https://prove2.me/submissions/2c577dee-3b4a-4d3b-a11c-728aa9aaa7da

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
theorem _root_.solution {f : R →+* S} (hf : Function.Injective f) {P : Poly R T p q κ} :
    IsHarmonic (MvPolynomial.map f P) ↔ IsHarmonic P :=
  ⟨fun h t a b => MvPolynomial.map_injective f hf (by rw [map_laplacian, h, map_zero]),
    fun h => h.map f⟩
end GlobalTheory.Harm
