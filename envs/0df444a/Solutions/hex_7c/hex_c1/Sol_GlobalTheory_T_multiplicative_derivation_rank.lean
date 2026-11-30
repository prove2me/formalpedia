-- Prove2me | solution 1 for GlobalTheory.T.multiplicative_derivation_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:17:46.615463+00:00
-- url     : https://prove2.me/submissions/5f699411-2f82-4985-8622-72dcff13637e

import Mathlib
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRank
import Mathlib
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Theorems.hex_fe.hex_76.Thm_GlobalTheory_CompanionTheory_PowerDerivation_finrank_eq_and_derivation_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (R : Type) [CommRing R] [Algebra k R] [Module.Finite k R] (D : Derivation k R R) (ε : R →ₐ[k] k),
    (∀ a : R, (⇑D)^[p] a = D a) → ∀ z₀ : R, IsUnit z₀ → D z₀ = z₀ →
      Module.finrank k R = p * Module.finrank k (LinearMap.ker (D : R →ₗ[k] R)) ∧
      ∃ z : R, ε (D z) ≠ 0 ∧ ∀ u : R →ₗ[k] k, (∀ a b : R, u (a * b) = u a * ε b + ε a * u b) →
        (∀ a : R, D a = 0 → u a = 0) → u z = 0 → u = 0 := by
  first | exact @GlobalTheory.CompanionTheory.PowerDerivation.finrank_eq_and_derivation_eq_zero | exact GlobalTheory.CompanionTheory.PowerDerivation.finrank_eq_and_derivation_eq_zero | (intros; apply GlobalTheory.CompanionTheory.PowerDerivation.finrank_eq_and_derivation_eq_zero <;> assumption)
end _root_.GlobalTheory.T
