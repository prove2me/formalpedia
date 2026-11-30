-- Prove2me | solution 1 for N4Code.universalStrictBetter_of_dCode_le_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T20:58:42.054274+00:00
-- url     : https://prove2.me/submissions/2901bca1-7b17-4318-83f0-19ae4f39991b

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_f6.hex_c0.Thm_N4Code_weight_strictAnti


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n)
    (hle : ∀ y : Word n, dCode C' y ≤ dCode C y)
    (hlt : ∃ y : Word n, dCode C' y < dCode C y) :
    UniversalStrictBetter C' C := by
  intro ε hε0 hε1
  have hwle : ∀ y : Word n, weight n ε (dCode C y) ≤ weight n ε (dCode C' y) := by
    intro y
    rcases lt_or_eq_of_le (hle y) with hlt' | heq
    · exact le_of_lt (weight_strictAnti hε0 hε1 hlt')
    · rw [heq]
  have hsum : (∑ y : Word n, weight n ε (dCode C y)) < ∑ y : Word n, weight n ε (dCode C' y) := by
    refine Finset.sum_lt_sum (fun y _ => hwle y) ?_
    rcases hlt with ⟨y, hy⟩
    exact ⟨y, Finset.mem_univ y, weight_strictAnti hε0 hε1 hy⟩
  unfold lambda
  change (1 / 4 : ℝ) * (∑ y : Word n, weight n ε (dCode C' y)) >
    (1 / 4 : ℝ) * (∑ y : Word n, weight n ε (dCode C y))
  have hquarter : 0 < (1 / 4 : ℝ) := by norm_num
  nlinarith [mul_lt_mul_of_pos_left hsum hquarter]
end N4Code
