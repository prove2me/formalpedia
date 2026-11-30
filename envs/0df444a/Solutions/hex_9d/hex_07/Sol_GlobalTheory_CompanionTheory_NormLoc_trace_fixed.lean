-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NormLoc.trace_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:38.421426+00:00
-- url     : https://prove2.me/submissions/3d7a6ce8-2090-4d7a-8f8f-34cc4e08ef36

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_2c.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapSecondProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Algebra.TensorProduct (includeRight)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormLoc
variable {O O' : Type} [CommRing O] [CommRing O'] [Algebra O O']
namespace GlobalTheory.CompanionTheory.NormLoc
theorem _root_.solution (ℓ : ℕ) (τ : O' ≃ₐ[O] O') (hτ : τ ^ ℓ = 1) (u : O') :
    τ (∑ j ∈ Finset.range ℓ, (τ ^ j) u) = ∑ j ∈ Finset.range ℓ, (τ ^ j) u := by
  rw [map_sum]
  have e := (Finset.sum_range_succ' (fun j => (τ ^ j) u) ℓ).symm.trans
    (Finset.sum_range_succ (fun j => (τ ^ j) u) ℓ)
  rw [hτ, pow_zero] at e
  rw [← add_right_cancel e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ', AlgEquiv.mul_apply]
end GlobalTheory.CompanionTheory.NormLoc
