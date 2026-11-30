-- Prove2me | solution 1 for FactorialHypergraph.RainbowCover.modulus_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:39:34.674836+00:00
-- url     : https://prove2.me/submissions/b2c07d16-32c1-4f71-8134-9983d30b2837

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover

set_option autoImplicit true
open FactorialHypergraph
open Finset
variable {L : ℕ}
open FactorialHypergraph.RainbowCover
namespace FactorialHypergraph.RainbowCover
theorem _root_.solution (C : RainbowCover L) : 0 < C.modulus := by
  refine Finset.prod_pos ?_
  intro q hq
  exact (C.prime_mem q hq).pos
end FactorialHypergraph.RainbowCover
