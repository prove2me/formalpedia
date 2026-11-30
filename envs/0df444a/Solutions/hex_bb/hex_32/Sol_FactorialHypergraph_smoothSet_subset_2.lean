-- Prove2me | solution 2 for FactorialHypergraph.smoothSet_subset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:03:47.592544+00:00
-- url     : https://prove2.me/submissions/86a82c44-7914-410b-a4bf-26bb38b5780c

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem solution (N : ℕ) : smoothSet N ⊆ Finset.Icc 1 N := by
  classical
  unfold smoothSet
  convert Finset.filter_subset _ _

