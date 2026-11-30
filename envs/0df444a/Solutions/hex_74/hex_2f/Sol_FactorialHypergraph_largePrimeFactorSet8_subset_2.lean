-- Prove2me | solution 2 for FactorialHypergraph.largePrimeFactorSet8_subset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:02:53.900684+00:00
-- url     : https://prove2.me/submissions/c324ba03-5b5d-40d1-928a-38db81285547

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (N : ℕ) :
    largePrimeFactorSetC 8 N ⊆ largePrimeFactorSet N := by
  intro i hi
  simp only [largePrimeFactorSet, largePrimeFactorSetC, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  obtain ⟨hI, q, hq, hdq, hlt⟩ := hi
  refine ⟨hI, q, hq, hdq, lt_of_le_of_lt ?_ hlt⟩
  have h1 : (1:ℝ) ≤ i := by exact_mod_cast hI.1
  have hnn : 0 ≤ (i:ℝ) * Real.log i := mul_nonneg (by linarith) (Real.log_nonneg h1)
  exact div_le_div_of_nonneg_left hnn (by norm_num) (by norm_num)

