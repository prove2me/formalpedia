-- Prove2me | solution 1 for FactorialHypergraph.mem_smoothSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:52:42.8011+00:00
-- url     : https://prove2.me/submissions/46e6959d-d937-445a-aeb9-19cdf71016de

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {N i : ℕ} :
    i ∈ smoothSet N ↔
      (1 ≤ i ∧ i ≤ N) ∧ (N : ℝ) / Real.log N < (i : ℝ) ∧
        ∀ q : ℕ, q.Prime → q ∣ fq i → q ≤ i := by
  simp [smoothSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]
end FactorialHypergraph
