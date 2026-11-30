-- Prove2me | solution 1 for FactorialHypergraph.sieve_conclusion_of_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:24:46.937767+00:00
-- url     : https://prove2.me/submissions/f3e3fb3c-703b-49c6-851d-e332fb352916

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit
import Theorems.hex_61.hex_29.Thm_FactorialHypergraph_total_mass_nonneg
import Theorems.hex_c7.hex_66.Thm_FactorialHypergraph_remainder_sum_nonneg

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (A : Finset ℕ) (a : ℕ → ℝ) (rho : ℕ → ℝ) (X D C : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hX : X = ∑ n ∈ A, a n) (hC : 1 ≤ C) :
    ∑ n ∈ A with (∀ ℓ ∈ (∅ : Finset ℕ), ¬ (ℓ ∣ n)), a n
      ≤ C * (X * ∏ ℓ ∈ (∅ : Finset ℕ), (1 - rho ℓ / (ℓ : ℝ))
          + ∑ d ∈ sieveDivisors (∅ : Finset ℕ) with (((d : ℕ) : ℝ) ≤ D),
              |(∑ n ∈ A with (d ∣ n), a n) - X * rho d / (d : ℝ)|) := by
  classical
  have hX0 : 0 ≤ X := by rw [hX]; exact total_mass_nonneg ha
  have hleft : ∑ n ∈ A with (∀ ℓ ∈ (∅ : Finset ℕ), ¬ (ℓ ∣ n)), a n = X := by
    simp [hX]
  have hR : 0 ≤ ∑ d ∈ sieveDivisors (∅ : Finset ℕ) with (((d : ℕ) : ℝ) ≤ D),
      |(∑ n ∈ A with (d ∣ n), a n) - X * rho d / (d : ℝ)| :=
    remainder_sum_nonneg _ _ _ _ _ _
  rw [hleft, Finset.prod_empty, mul_one]
  nlinarith
end FactorialHypergraph
