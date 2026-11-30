-- Prove2me | solution 1 for GlobalTheory.T.semilinear_iterate_prime_pow_sub_mem_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:04:06.566939+00:00
-- url     : https://prove2.me/submissions/4f5acb6c-c10b-4a1f-a34e-dcf7dd52b566

import Mathlib
import Definitions.hex_d8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearIteratePrimePowSubMemFiltration
import Mathlib
import Definitions.hex_56.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearIteratePrimePowSubMemFiltrationStatement
import Theorems.hex_ca.hex_b0.Thm_GlobalTheory_semilinear_iterate_prime_pow_sub_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (A N : Type) [CommRing A] [AddCommGroup N] [Module A N] (n : Ideal A) (γ : A →+* A) (Y : N →+ N), (∀ a x, Y (a • x) = γ a • Y x) → (∀ (k : ℕ), ∀ a ∈ n ^ k, γ a - a ∈ n ^ (k + 1)) → (∀ x, Y x - x ∈ n • (⊤ : Submodule A N)) → ∀ b : ℕ, 1 ≤ b → ∀ x, Y^[l ^ b] x - x ∈ (Ideal.span {((l : A)) ^ 2} ⊔ n ^ (l ^ (b - 1))) • (⊤ : Submodule A N) := by
  first | exact @GlobalTheory.semilinear_iterate_prime_pow_sub_mem | exact GlobalTheory.semilinear_iterate_prime_pow_sub_mem | (intros; apply GlobalTheory.semilinear_iterate_prime_pow_sub_mem <;> assumption)
end _root_.GlobalTheory.T
