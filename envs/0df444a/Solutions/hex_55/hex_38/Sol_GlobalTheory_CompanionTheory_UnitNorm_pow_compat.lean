-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitNorm.pow_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:17.160591+00:00
-- url     : https://prove2.me/submissions/eff9a0d5-be0c-417e-bf52-0a8c1d59ec01

import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_b6.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapIntegralProperty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitNorm
open PositivityTheory.Rg.Tf.Loc
noncomputable section
variable {k E O O' : Type} [Field k] [Field E] [Algebra k E] [CommRing O] [CommRing O']
  [Algebra O O'] [Algebra O k] [Algebra O E] [IsScalarTower O k E]
namespace GlobalTheory.CompanionTheory.UnitNorm
theorem _root_.solution (j : O' →ₐ[O] E) (σ : E ≃ₐ[k] E) (τ : O' ≃ₐ[O] O')
    (hτ : ∀ x, σ (j x) = j (τ x)) (i : ℕ) (x : O') : (σ ^ i) (j x) = j ((τ ^ i) x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hτ, ih]
end GlobalTheory.CompanionTheory.UnitNorm
