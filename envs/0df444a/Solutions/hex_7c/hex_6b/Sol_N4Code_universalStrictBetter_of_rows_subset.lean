-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_rows_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:47.736067+00:00
-- url     : https://prove2.me/submissions/cc210fbc-a260-4cf5-8f7d-e827f0585822

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_38.hex_01.Thm_N4Code_dCode_le_of_rows_subset
import Theorems.hex_d4.hex_e5.Thm_N4Code_dCode_lt_of_new_row
import Theorems.hex_f6.hex_c0.Thm_N4Code_weight_strictAnti


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n)
    (hsup : ∀ j : Fin 4, ∃ j' : Fin 4, row C j = row C' j')
    (hnew : ∃ j' : Fin 4, ∀ j : Fin 4, row C j ≠ row C' j') :
    UniversalStrictBetter C' C := by
  intro ε hε0 hε1
  rcases hnew with ⟨j', hne⟩
  have hwle : ∀ y : Word n, weight n ε (dCode C y) ≤ weight n ε (dCode C' y) := by
    intro y
    have hle : dCode C' y ≤ dCode C y := dCode_le_of_rows_subset C C' y hsup
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact le_of_lt (weight_strictAnti hε0 hε1 hlt)
    · rw [heq]
  have hwlt : weight n ε (dCode C (row C' j')) < weight n ε (dCode C' (row C' j')) := by
    exact weight_strictAnti hε0 hε1 (dCode_lt_of_new_row C C' j' hne)
  have hsumlt : (∑ y : Word n, weight n ε (dCode C y)) < ∑ y : Word n, weight n ε (dCode C' y) := by
    refine Finset.sum_lt_sum (fun y _ => hwle y) ?_
    exact ⟨row C' j', Finset.mem_univ (row C' j'), hwlt⟩
  unfold lambda
  change (1 / 4 : ℝ) * (∑ y : Word n, weight n ε (dCode C' y)) >
    (1 / 4 : ℝ) * (∑ y : Word n, weight n ε (dCode C y))
  have hquarter : 0 < (1 / 4 : ℝ) := by norm_num
  nlinarith [mul_lt_mul_of_pos_left hsumlt hquarter]
end N4Code
