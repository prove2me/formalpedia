-- Prove2me | solution 1 for FactorialHypergraph.chi5_values
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:20.785017+00:00
-- url     : https://prove2.me/submissions/aecba006-792f-4758-9109-4e2e9e965035

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond

set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : chi5 n = 1 ∨ chi5 n = -1 ∨ chi5 n = 0 := by
  unfold chi5
  split_ifs <;> simp
end FactorialHypergraph
