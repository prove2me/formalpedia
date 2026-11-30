-- Prove2me | solution 1 for GlobalTheory.T.pow_dvd_entries_of_mul_eq_diagonal_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:41.959871+00:00
-- url     : https://prove2.me/submissions/3ef3e9a5-7c8f-4be1-9a90-93c8e40e34b8

import Mathlib
import Definitions.hex_98.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMatrixComatrixDivisible
import Mathlib
import Definitions.hex_7f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMatrixComatrixDivisibleStatement
import Theorems.hex_9d.hex_49.Thm_GlobalTheory_frobenius_matrix_comatrix_divisible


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
theorem _root_.solution : ∀ {R : Type} [CommRing R] [IsDomain R] (d N N₀ q : ℕ) (p : Fin d → ℕ) (ξ : R) (A A' B B' c c' V₀ V₀' : Matrix (Fin d) (Fin d) R), ξ ≠ 0 → B * B' = 1 → c * c' = 1 → V₀ * V₀' = 1 → A * A' = ξ ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) R) → ξ ^ q • (A * B * c) = ξ ^ N • (V₀ * Matrix.diagonal (fun j => ξ ^ p j)) → N₀ ≤ N → (∀ i, |(p i : ℤ) - q| ≤ N₀) → (∀ i j, ξ ^ (N - N₀) ∣ A i j) ∧ ∀ i j, ξ ^ (N - N₀) ∣ A' i j := by
  first | (exact @GlobalTheory.frobenius_matrix_comatrix_divisible) | (exact GlobalTheory.frobenius_matrix_comatrix_divisible) | (intros; apply GlobalTheory.frobenius_matrix_comatrix_divisible  <;> assumption)
end _root_.GlobalTheory.T
