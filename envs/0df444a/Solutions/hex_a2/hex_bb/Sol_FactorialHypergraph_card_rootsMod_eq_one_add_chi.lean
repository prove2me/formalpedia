-- Prove2me | solution 1 for FactorialHypergraph.card_rootsMod_eq_one_add_chi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:00.157432+00:00
-- url     : https://prove2.me/submissions/369f8f47-99be-4253-b5c0-e294a72d23bd

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_de.hex_38.Thm_FactorialHypergraph_card_rootsMod

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ((rootsMod p).card : ℤ) = 1 + legendreSym 5 p := by
  have hr : legendreSym p ((5 : ℕ) : ℤ) = legendreSym 5 ((p : ℕ) : ℤ) :=
    legendreSym.quadratic_reciprocity_one_mod_four (by norm_num) hp2
  push_cast at hr
  rw [card_rootsMod p hp2, hr]
  ring
end FactorialHypergraph
