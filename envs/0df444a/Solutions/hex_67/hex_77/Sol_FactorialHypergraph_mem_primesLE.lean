-- Prove2me | solution 1 for FactorialHypergraph.mem_primesLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:48:23.534219+00:00
-- url     : https://prove2.me/submissions/0791b275-f4c3-4d0b-ae68-67440a84e149

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {n p : ℕ} : p ∈ primesLE n ↔ p ≤ n ∧ p.Prime := by
  simp [primesLE, Finset.mem_filter, Finset.mem_range]
end FactorialHypergraph
