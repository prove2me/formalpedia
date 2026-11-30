-- Prove2me | solution 1 for FactorialHypergraph.abs_sum_chi5_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:40:40.938481+00:00
-- url     : https://prove2.me/submissions/35b8b8d5-2266-46ba-b889-4bdb8772a393

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_0d.hex_da.Thm_FactorialHypergraph_sum_chi5_eq

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (N : ℕ) : |∑ n ∈ Finset.Icc 1 N, chi5 n| ≤ 1 := by
  rw [sum_chi5_eq]
  split_ifs <;> norm_num
end FactorialHypergraph
