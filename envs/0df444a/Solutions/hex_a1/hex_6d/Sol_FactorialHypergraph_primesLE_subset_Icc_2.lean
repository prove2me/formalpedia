-- Prove2me | solution 2 for FactorialHypergraph.primesLE_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:52:18.404134+00:00
-- url     : https://prove2.me/submissions/5854d248-36b2-4914-bd48-328f25cd03d7

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction

theorem solution (N : ℕ) : primesLE N ⊆ Finset.Icc 1 N := by
  intro x hx
  simp only [primesLE, Finset.mem_filter, Finset.mem_range] at hx
  simp only [Finset.mem_Icc]
  exact ⟨hx.2.one_lt.le, by omega⟩

