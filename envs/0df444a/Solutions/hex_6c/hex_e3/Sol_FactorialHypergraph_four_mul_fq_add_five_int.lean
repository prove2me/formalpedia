-- Prove2me | solution 1 for FactorialHypergraph.four_mul_fq_add_five_int
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:05.845218+00:00
-- url     : https://prove2.me/submissions/5cf625e3-b4c1-4555-b418-c97931695710

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (t : ℤ) : 4 * (t ^ 2 + 3 * t + 1) + 5 = (2 * t + 3) ^ 2 := by
  ring
end FactorialHypergraph
