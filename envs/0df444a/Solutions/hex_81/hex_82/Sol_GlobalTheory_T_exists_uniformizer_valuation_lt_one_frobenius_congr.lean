-- Prove2me | solution 1 for GlobalTheory.T.exists_uniformizer_valuation_lt_one_frobenius_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:36:11.068634+00:00
-- url     : https://prove2.me/submissions/d69a4ff3-2e50-42b6-89bf-0138a67a9aab

import Mathlib
import Definitions.hex_c0.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorValuationPrimeDvdPowSubOfFinitePa
import Mathlib
import Definitions.hex_19.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGeneratorValuationPrimeDvdPowSubOfFinitePaStatement
import Theorems.hex_90.hex_a7.Thm_GlobalTheory_exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt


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
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra ℤ_[p] Ω], Function.Injective (algebraMap ℤ_[p] Ω) →
  ∀ v : Valuation Ω NNReal, (∀ x : Ω, IsIntegral ℤ_[p] x → v x ≤ 1) → v (p : Ω) < 1 →
  ∀ R : Subalgebra ℤ_[p] Ω, Module.Finite ℤ_[p] R → IsPrincipalIdealRing R →
  ∃ π ∈ R, π ≠ 0 ∧ v π < 1 ∧ (p : Ω) / π ∈ R ∧ ∃ f : ℕ, 0 < f ∧ ∀ t ∈ R, (t ^ p ^ f - t) / π ∈ R := by
  first | exact @GlobalTheory.exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt | exact GlobalTheory.exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt | (intros; apply GlobalTheory.exists_generator_valuation_prime_dvd_pow_sub_of_finite_padicInt <;> assumption)
end _root_.GlobalTheory.T
