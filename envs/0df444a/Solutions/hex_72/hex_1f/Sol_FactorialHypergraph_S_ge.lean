-- Prove2me | solution 1 for FactorialHypergraph.S_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:02:41.662603+00:00
-- url     : https://prove2.me/submissions/d9150073-053c-4175-a9ee-9815ee138b3b

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_77.hex_98.Thm_FactorialHypergraph_abs_S_sub_S_le

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {N : ℕ} (hN : 5 ≤ N) : (1 : ℝ) / 12 ≤ S N := by
  have h5 : S 5 = 5 / 12 := by norm_num [S, chi5, Finset.sum_Icc_succ_top]
  have h := abs_S_sub_S_le (M := 5) (N := N) (by norm_num) hN
  rw [h5] at h
  have := abs_le.mp h
  norm_num at this ⊢
  linarith [this.1]
end FactorialHypergraph
