-- Prove2me | solution 1 for FactorialHypergraph.mem_largePrimeFactorSetC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:12:50.374296+00:00
-- url     : https://prove2.me/submissions/0c2bd2b6-79e1-4ae6-bf98-f3fa35121e0a

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {c : ℝ} {N i : ℕ} :
    i ∈ largePrimeFactorSetC c N ↔
      (1 ≤ i ∧ i ≤ N) ∧ ∃ q : ℕ, q.Prime ∧ q ∣ fq i ∧ (i : ℝ) * Real.log i / c < q := by
  simp [largePrimeFactorSetC, Finset.mem_filter, Finset.mem_Icc, and_assoc]
end FactorialHypergraph
