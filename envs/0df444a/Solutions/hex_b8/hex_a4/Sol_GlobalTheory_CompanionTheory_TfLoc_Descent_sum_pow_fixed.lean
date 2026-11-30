-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TfLoc.Descent.sum_pow_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:33.95125+00:00
-- url     : https://prove2.me/submissions/2dda2f71-2147-4ecd-9d9b-d7ced80a7ce4

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_53.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedExtensionIntegralBasis
import Definitions.hex_44.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeThirdProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc GlobalTheory.CompanionTheory.TfLoc.Descent
variable {k E : Type*} [Field k] [Field E] [Algebra k E]
namespace GlobalTheory.CompanionTheory.TfLoc.Descent
theorem _root_.solution (σ : E ≃ₐ[k] E) {ℓ : ℕ} (hℓ : σ ^ ℓ = 1) (z : E) :
    σ (∑ j ∈ Finset.range ℓ, (σ ^ j) z) = ∑ j ∈ Finset.range ℓ, (σ ^ j) z := by
  rw [map_sum]
  have h : ∀ j, σ ((σ ^ j) z) = (σ ^ (j + 1)) z := fun j => by
    rw [pow_succ', AlgEquiv.mul_apply]
  simp_rw [h]
  have h1 := Finset.sum_range_succ (fun j => (σ ^ j) z) ℓ
  have h2 := Finset.sum_range_succ' (fun j => (σ ^ j) z) ℓ
  have h3 : (σ ^ ℓ) z = (σ ^ 0) z := by rw [hℓ]; simp
  rw [h1, h3] at h2
  exact (add_right_cancel h2).symm
end GlobalTheory.CompanionTheory.TfLoc.Descent
