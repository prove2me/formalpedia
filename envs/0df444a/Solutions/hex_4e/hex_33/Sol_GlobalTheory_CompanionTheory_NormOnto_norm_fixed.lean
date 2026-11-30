-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormOnto.norm_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:17:44.254086+00:00
-- url     : https://prove2.me/submissions/c33d77a0-41c4-4b55-b307-b89e11ff92b9

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_0a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapFirstProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormOnto
variable {B : Type*} [CommRing B]
namespace GlobalTheory.CompanionTheory.NormOnto
theorem _root_.solution (T : RingAut B) (ℓ : ℕ) (hℓ : 0 < ℓ) (hT : T ^ ℓ = 1) (c : B) :
    T (∏ i ∈ range ℓ, (T ^ i) c) = ∏ i ∈ range ℓ, (T ^ i) c := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  have hs : ∀ i, T ((T ^ i) c) = (T ^ (i + 1)) c := fun i => by
    rw [pow_succ']; rfl
  rw [map_prod]
  simp only [hs]
  rw [prod_range_succ, prod_range_succ' (fun i => (T ^ i) c), hT]
  simp
end GlobalTheory.CompanionTheory.NormOnto
