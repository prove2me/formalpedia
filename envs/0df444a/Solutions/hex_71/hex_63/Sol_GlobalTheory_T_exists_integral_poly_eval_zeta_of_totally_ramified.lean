-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_poly_eval_zeta_of_totally_ramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:24:41.529371+00:00
-- url     : https://prove2.me/submissions/08b9b775-2b4d-4379-91d1-6e9fe3a05941

import Mathlib
import Definitions.hex_70.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralPolyOfPrimitiveRootTotallyRamified
import Mathlib
import Definitions.hex_b0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralPolyOfPrimitiveRootTotallyRamifiedStatement
import Theorems.hex_6b.hex_7c.Thm_GlobalTheory_exists_integral_poly_of_primitiveRoot_totally_ramified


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (Ω : Type) [Field Ω] [CharZero Ω] (A : ValuationSubring Ω), A.valuation (l : Ω) < 1 → ∀ (K : Subfield Ω), (∀ x ∈ K, x ≠ 0 → ∃ k : ℤ, A.valuation x = A.valuation (l : Ω) ^ k) → ∀ (m : ℕ), 1 ≤ m → ∀ ζ : Ω, IsPrimitiveRoot ζ (l ^ m) → A.valuation (ζ - 1) ^ Nat.totient (l ^ m) = A.valuation (l : Ω) → ∀ u ∈ A, (∃ Q : Polynomial Ω, (∀ x ∈ Q.coeffs, x ∈ K) ∧ Q.eval ζ = u) → ∃ P : Polynomial Ω, (∀ x ∈ P.coeffs, x ∈ A ∧ x ∈ K) ∧ P.eval ζ = u := by
  first | exact @GlobalTheory.exists_integral_poly_of_primitiveRoot_totally_ramified | exact GlobalTheory.exists_integral_poly_of_primitiveRoot_totally_ramified | (intros; apply GlobalTheory.exists_integral_poly_of_primitiveRoot_totally_ramified <;> assumption)
end _root_.GlobalTheory.T
