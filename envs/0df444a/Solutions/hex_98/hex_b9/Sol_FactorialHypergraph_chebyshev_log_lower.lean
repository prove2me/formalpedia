-- Prove2me | solution 1 for FactorialHypergraph.chebyshev_log_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:35.500821+00:00
-- url     : https://prove2.me/submissions/23b6d032-484b-4815-920d-801dc6d5cdae

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Theorems.hex_16.hex_95.Thm_FactorialHypergraph_centralBinom_le_pow

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * Real.log 4 < Real.log n + (piCard (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
  have hcb : n.centralBinom ≤ (2 * n) ^ piCard (2 * n) := centralBinom_le_pow n (by omega)
  have h1 : 4 ^ n < n * n.centralBinom := Nat.four_pow_lt_mul_centralBinom n hn
  have h3 : (4 : ℕ) ^ n < n * (2 * n) ^ piCard (2 * n) :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left n hcb)
  have h4 : ((4 : ℝ)) ^ n < (n : ℝ) * ((2 * n : ℕ) : ℝ) ^ piCard (2 * n) := by
    exact_mod_cast h3
  have h5 := Real.log_lt_log (by positivity) h4
  rw [Real.log_pow] at h5
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have : (0 : ℕ) < n := by omega
    exact_mod_cast this
  have h6 : Real.log ((n : ℝ) * ((2 * n : ℕ) : ℝ) ^ piCard (2 * n))
      = Real.log n + (piCard (2 * n) : ℝ) * Real.log ((2 * n : ℕ) : ℝ) := by
    rw [Real.log_mul (ne_of_gt hnpos) (by positivity), Real.log_pow]
  rw [h6] at h5
  push_cast at h5 ⊢
  linarith
end FactorialHypergraph
