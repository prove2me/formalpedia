-- Prove2me | solution 1 for GlobalTheory.T.exists_monomial_of_multiplicative_of_single_eq_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:31:44.902858+00:00
-- url     : https://prove2.me/submissions/5611318d-62ee-4c63-81c0-06399a41e400

import Mathlib
import Definitions.hex_ad.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentMonomialOfMultiplicative
import Definitions.hex_3c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LaurentMonomialOfMultiplicativeStatement
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_laurentMonomial_of_multiplicative


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (χ : (Fin n → ℂ) → ℂ), χ 1 = 1 → (∀ s t : Fin n → ℂ, (∀ i, s i ≠ 0) → (∀ i, t i ≠ 0) → χ (s * t) = χ s * χ t) → (∀ i : Fin n, ∃ k : ℤ, ∀ t : ℂ, t ≠ 0 → χ (Pi.mulSingle i t) = t ^ k) → ∃ μ : Fin n → ℤ, ∀ d : Fin n → ℂ, (∀ i, d i ≠ 0) → χ d = ∏ i, d i ^ μ i := by
  first | exact @GlobalTheory.laurentMonomial_of_multiplicative | exact GlobalTheory.laurentMonomial_of_multiplicative | (intros; apply GlobalTheory.laurentMonomial_of_multiplicative <;> assumption)
end _root_.GlobalTheory.T
