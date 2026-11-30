-- Prove2me | solution 1 for FactorialHypergraph.chi5_eq_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:13:51.764049+00:00
-- url     : https://prove2.me/submissions/b4c78ccc-d007-43ec-ad49-bf2ca18c5ceb

import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : chi5 n = 1 ↔ (n % 5 = 1 ∨ n % 5 = 4) := by
  unfold chi5
  have h : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases h5 : (n % 5) <;> norm_num
end FactorialHypergraph
