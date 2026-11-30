-- Prove2me | solution 1 for FactorialHypergraph.fq_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:32:30.884265+00:00
-- url     : https://prove2.me/submissions/10052979-290b-45c8-bc79-a46f7b07fe2c

import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_f0.hex_ae.Def_FactorialHypergraph_Estimates
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Theorems.hex_35.hex_a1.Thm_FactorialHypergraph_fq_pos

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) : fq i ≠ 0 := (fq_pos i).ne'
end FactorialHypergraph
