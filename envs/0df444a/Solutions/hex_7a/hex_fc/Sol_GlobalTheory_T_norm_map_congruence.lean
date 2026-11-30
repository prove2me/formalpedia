-- Prove2me | solution 1 for GlobalTheory.T.norm_map_congruence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:01.61846+00:00
-- url     : https://prove2.me/submissions/50d0c3eb-e68a-41de-b589-f7e72a17fb1e

import Mathlib
import Definitions.hex_e3.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapCongruence
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_d3.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMapCongruenceStatement
import Theorems.hex_41.hex_be.Thm_GlobalTheory_CompanionTheory_AdicApprox_exists_unit_eq_of_successive_approximation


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
theorem _root_.solution : ∀ (O S : Type) [CommRing O] [CommRing S] [Algebra O S] (I : Ideal O) [IsAdicComplete I S] (Q : ℕ → Ideal S) (N₀ : ℕ) (Nm : S → S) (t : S) (P₁ : Sˣ), (∀ m, Q (m + 1) ≤ Q m) → (∀ k, Q (N₀ * k + 1) ≤ Ideal.map (algebraMap O S) (I ^ k)) → Ideal.map (algebraMap O S) I ≤ Q 1 → (∀ x ∈ Q 1, IsUnit (1 + x)) → (∀ (k : ℕ) (x y : S), x - y ∈ Ideal.map (algebraMap O S) (I ^ k) → Nm x - Nm y ∈ Ideal.map (algebraMap O S) (I ^ k)) → t - Nm (P₁ : S) ∈ Q 1 → (∀ m, 1 ≤ m → ∀ P : Sˣ, t - Nm (P : S) ∈ Q m → ∃ P' : Sˣ, (P' : S) - (P : S) ∈ Q m ∧ t - Nm (P' : S) ∈ Q (m + 1)) → ∃ L : Sˣ, Nm (L : S) = t := by
  first | exact @GlobalTheory.CompanionTheory.AdicApprox.exists_unit_eq_of_successive_approximation | exact GlobalTheory.CompanionTheory.AdicApprox.exists_unit_eq_of_successive_approximation | (intros; apply GlobalTheory.CompanionTheory.AdicApprox.exists_unit_eq_of_successive_approximation <;> assumption)
end _root_.GlobalTheory.T
