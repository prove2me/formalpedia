-- Prove2me | solution 1 for Cao2026.lambda4_mem_rdiep
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:06:16.870521+00:00
-- url     : https://prove2.me/submissions/59aa2d30-5845-4909-9c94-544eff6ab271

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026

open Polynomial Matrix in
theorem solution : Λ4 ∈ RDIEP 4 := by
  refine ⟨D4, ?_, ?_⟩
  · rw [mem_doublyStochastic]
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [D4] <;> norm_num
    · ext i; fin_cases i <;> simp [D4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> norm_num
    · ext j; fin_cases j <;> simp [D4, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> norm_num
  · rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.sum_univ_zero, Matrix.det_fin_zero]
    simp [charmatrix_apply, D4, Λ4, Fin.succAbove, Fin.lt_def, Matrix.submatrix, Fin.prod_univ_four]
    apply Polynomial.funext
    intro x
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_neg, eval_one, eval_ofNat]
    have hs : Real.sqrt 209 ^ 2 = 209 := Real.sq_sqrt (by norm_num)
    linear_combination ((x - 1) * (x - 1 / 2) / 400) * hs


