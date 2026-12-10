-- Prove2me | solution 1 for Golovanov2026ParallelSum.cycle_inputs_five
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:20:20.765465+00:00
-- url     : https://prove2.me/submissions/7cb16d35-65df-40eb-bf41-b8af27dd944b

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

set_option maxHeartbeats 2000000 in
theorem solution :
    let N5 : Matrix (Fin 5) (Fin 5) ℚ := !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 0, 0, 0, 0, 0]
    let C5 : Matrix (Fin 5) (Fin 5) ℚ := !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 1, 0, 0, 0, 0]
    IsRegularNilpotent N5 ∧ IsRegularNilpotent C5 ∧ (N5 + C5).det = 8 ∧
      parallelSum N5 C5 = !![0, 1/2, 0, 0, 0; 0, 0, 1/2, 0, 0; 0, 0, 0, 1/2, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] ∧
      (parallelSum N5 C5) ^ 3 ≠ 0 ∧ (parallelSum N5 C5) ^ 4 = 0 := by
  have hd : (!![0, 2, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 0, 2, 0; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0] : Matrix (Fin 5) (Fin 5) ℚ).det = 8 := by
    rw [Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_five]
    rw [Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_four, Matrix.submatrix, Fin.succAbove, Fin.lt_def]
    rw [Matrix.det_fin_three]
    simp [Fin.succAbove, Fin.lt_def, Fin.castSucc]
    norm_num
  intro N C
  have hinv : (N + C)⁻¹ = !![0, 0, 0, 0, 1; 1/2, 0, 0, 0, 0; 0, 1/2, 0, 0, 0; 0, 0, 1/2, 0, 0; 0, 0, 0, 1, 0] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hP : parallelSum N C = !![0, 1/2, 0, 0, 0; 0, 0, 1/2, 0, 0; 0, 0, 0, 1/2, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
    rw [parallelSum, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, Matrix.mul_apply, Fin.sum_univ_succ]
  have h2 : parallelSum N C ^ 2 = !![0, 0, 1/4, 0, 0; 0, 0, 0, 1/4, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
    rw [hP, pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have h3 : parallelSum N C ^ 3 = !![0, 0, 0, 1/8, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0] := by
    rw [pow_succ, h2, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hC2 : C ^ 2 = !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 1, 0, 0, 0] := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_succ]
  have hC4 : C ^ 4 = !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 1, 0] := by
    rw [show C ^ 4 = C ^ 2 * C ^ 2 by rw [← pow_add], hC2]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, hP, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]
  · show N ^ 4 ≠ 0
    intro h; have := congrFun (congrFun h 0) 4
    simp [N, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ] at this
  · rw [pow_succ, hC4]
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_succ]
  · show C ^ 4 ≠ 0
    rw [hC4]; intro h; have := congrFun (congrFun h 4) 3; simp at this
  · have hS : N + C = !![0, 2, 0, 0, 0; 0, 0, 2, 0, 0; 0, 0, 0, 2, 0; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N, C] <;> norm_num
    rw [hS, hd]
  · rw [h3]; intro h; have := congrFun (congrFun h 0) 3; simp at this
  · rw [pow_succ, h3, hP]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]


