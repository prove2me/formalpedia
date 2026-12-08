-- Prove2me | solution 2 for FactorialHypergraph.four_mul_fq_add_five_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:18.157379+00:00
-- url     : https://prove2.me/submissions/26bbddf9-f8ea-4036-aeeb-094648c81945

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
set_option autoImplicit true
open FactorialHypergraph
open Finset
theorem solution (t : ℤ) : 4 * (t ^ 2 + 3 * t + 1) + 5 = (2 * t + 3) ^ 2 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
