-- Prove2me | solution 1 for FactorialHypergraph.interval_condition_of_bounded_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:48.01199+00:00
-- url     : https://prove2.me/submissions/a11748b6-e4f9-4699-aca8-bcc672093c30

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {P : Finset ℕ} {rho : ℕ → ℝ} {C₁ y : ℝ}
    (hC₁ : 0 ≤ C₁) (hPy : ∀ ℓ ∈ P, ((ℓ : ℕ) : ℝ) ≤ y)
    (h : ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ → w₂ ≤ y →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log (w₂ / w₁) + C₁) :
    ∀ w₁ w₂ : ℝ, 2 ≤ w₁ → w₁ ≤ w₂ →
      ∑ ℓ ∈ P with (w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂),
          rho ℓ * Real.log ℓ / (ℓ : ℝ) ≤ Real.log (w₂ / w₁) + C₁ := by
  classical
  intro w₁ w₂ hw₁ hw₁₂
  have hw₁0 : (0 : ℝ) < w₁ := by linarith
  have hlognn : 0 ≤ Real.log (w₂ / w₁) :=
    Real.log_nonneg ((one_le_div hw₁0).mpr hw₁₂)
  rcases le_or_gt w₂ y with hy | hy
  · exact h w₁ w₂ hw₁ hw₁₂ hy
  · rcases le_or_gt w₁ y with hwy | hwy
    · -- `w₁ ≤ y < w₂`: the sum over `(w₁, w₂]` equals the sum over `(w₁, y]`
      have hset : P.filter (fun ℓ => w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂)
          = P.filter (fun ℓ => w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ y) := by
        refine Finset.filter_congr (fun ℓ hl => ?_)
        constructor
        · rintro ⟨h1, -⟩; exact ⟨h1, hPy ℓ hl⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, le_trans h2 hy.le⟩
      rw [hset]
      refine le_trans (h w₁ y hw₁ hwy le_rfl) ?_
      have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hw₁0 hwy
      have hmono : Real.log (y / w₁) ≤ Real.log (w₂ / w₁) := by
        refine Real.log_le_log (by positivity) ?_
        gcongr
      linarith
    · -- `y < w₁`: the sum is empty
      have hempty : P.filter (fun ℓ => w₁ < ((ℓ : ℕ) : ℝ) ∧ ((ℓ : ℕ) : ℝ) ≤ w₂) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr (fun ℓ hl => ?_)
        rintro ⟨h1, -⟩
        exact absurd (lt_of_lt_of_le h1 (hPy ℓ hl)) (not_lt.mpr hwy.le)
      rw [hempty, Finset.sum_empty]
      linarith
end FactorialHypergraph
