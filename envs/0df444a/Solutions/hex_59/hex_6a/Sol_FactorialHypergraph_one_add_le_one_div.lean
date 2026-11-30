-- Prove2me | solution 1 for FactorialHypergraph.one_add_le_one_div
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:03:10.418533+00:00
-- url     : https://prove2.me/submissions/c89ceb77-24b5-47d4-bdc6-531c01cee6ce

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 1 + r ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith
end FactorialHypergraph
