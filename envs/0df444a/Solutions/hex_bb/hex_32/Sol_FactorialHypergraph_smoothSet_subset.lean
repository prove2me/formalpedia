-- Prove2me | solution 1 for FactorialHypergraph.smoothSet_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:02:48.163672+00:00
-- url     : https://prove2.me/submissions/e9c58841-4ec7-4cc0-b219-86ad90e375e2

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_98.hex_3f.Thm_FactorialHypergraph_mem_smoothSet

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : smoothSet N ⊆ Finset.Icc 1 N := by
  classical
  intro i hi
  exact Finset.mem_Icc.mpr (mem_smoothSet.mp hi).1
end FactorialHypergraph
