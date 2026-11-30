-- Prove2me | solution 1 for FactorialHypergraph.sum_factorization_five_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:32:16.404784+00:00
-- url     : https://prove2.me/submissions/3fbe6684-0a37-4e19-b47d-44580d5a5e8e

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_84.hex_f3.Thm_FactorialHypergraph_fq_ne_zero
import Theorems.hex_c1.hex_12.Thm_FactorialHypergraph_not_twentyfive_dvd_fq


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (E : Finset ℕ) :
    ∑ i ∈ E, (fq i).factorization 5 ≤ E.card := by
  classical
  calc ∑ i ∈ E, (fq i).factorization 5 ≤ ∑ _i ∈ E, 1 := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_contra hcon
        have h2 : 2 ≤ (fq i).factorization 5 := by omega
        have hdvd : (5 : ℕ) ^ 2 ∣ fq i :=
          (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) (fq_ne_zero i)).mpr h2
        exact not_twentyfive_dvd_fq i (by norm_num at hdvd ⊢; exact hdvd)
    _ = E.card := by simp
end FactorialHypergraph
