-- Prove2me | solution 1 for FactorialHypergraph.chi5_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:03:30.578252+00:00
-- url     : https://prove2.me/submissions/4d823a7d-f90b-4df5-b212-34d0815212eb

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution : chi5 5 = 0 := by unfold chi5; norm_num
end FactorialHypergraph
