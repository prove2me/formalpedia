-- Prove2me | solution 1 for GlobalTheory.T.cauchy_product_partial_sums_dvd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:06:59.268508+00:00
-- url     : https://prove2.me/submissions/c2cb3a99-93f9-4761-8a8c-ac3eaf4462cf

import Mathlib
import Definitions.hex_14.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyProductPartialSumsDvdPow
import Mathlib
import Definitions.hex_52.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CauchyProductPartialSumsDvdPowStatement
import Theorems.hex_21.hex_a1.Thm_GlobalTheory_cauchy_product_dvd_pow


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] (x : R) (α β : ℕ → R) (A B : R), (∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, x ^ r ∣ A - ∑ p ∈ Finset.range n, α p) → (∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, x ^ r ∣ B - ∑ q ∈ Finset.range n, β q) → ∀ r : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, x ^ r ∣ A * B - ∑ k ∈ Finset.range n, ∑ p ∈ Finset.range (k + 1), α p * β (k - p) := by
  first | exact @GlobalTheory.cauchy_product_dvd_pow | exact GlobalTheory.cauchy_product_dvd_pow | (intros; apply GlobalTheory.cauchy_product_dvd_pow <;> assumption)
end _root_.GlobalTheory.T
