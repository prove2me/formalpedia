-- Prove2me | solution 1 for FactorialHypergraph.largePrimeFactorSet8_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:25:12.65493+00:00
-- url     : https://prove2.me/submissions/f7fb46e0-b7bd-4369-8006-428725b77181

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Theorems.hex_d9.hex_8e.Thm_FactorialHypergraph_largePrimeFactorSetC_subset

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) :
    largePrimeFactorSetC 8 N ⊆ largePrimeFactorSet N :=
  largePrimeFactorSetC_subset (by norm_num) (by norm_num) N
end FactorialHypergraph
