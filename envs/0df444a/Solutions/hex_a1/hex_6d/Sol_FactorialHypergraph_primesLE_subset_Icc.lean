-- Prove2me | solution 1 for FactorialHypergraph.primesLE_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:17:48.777862+00:00
-- url     : https://prove2.me/submissions/19f4bd6e-603a-4e37-8809-4508a88f708d

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_a8.hex_0e.Def_FactorialHypergraph_MertensSecond
import Theorems.hex_67.hex_77.Thm_FactorialHypergraph_mem_primesLE


set_option autoImplicit true
open FactorialHypergraph
open Finset ArithmeticFunction
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : primesLE N ⊆ Finset.Icc 1 N := by
  intro p hp
  obtain ⟨hpN, hpp⟩ := mem_primesLE.mp hp
  exact Finset.mem_Icc.mpr ⟨hpp.one_lt.le.trans' (by norm_num), hpN⟩
end FactorialHypergraph
