-- Prove2me | solution 1 for Golovanov2026ParallelSum.example_nonnilpotent_target
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:21:45.617106+00:00
-- url     : https://prove2.me/submissions/484112a4-a05e-441e-a4df-c1a619f52c97

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

set_option maxHeartbeats 2000000 in
theorem solution :
    let N : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 0, 0, 0; 1, 0, -1/6, 2/3; 1, 0, 1/3, 2/3; 1, 0, -1/6, -1/3]
    let C : Matrix (Fin 4) (Fin 4) ℚ :=
      !![0, 1, 2/3, -1/6; 0, 0, 0, 0; 0, 1, -1/3, -1/6; 0, 1, 2/3, 1/3]
    N ^ 4 = 0 ∧ C ^ 4 = 0 ∧ N ^ 3 = -(1/2 : ℚ) • E 1 0 ∧ C ^ 3 = -(1/2 : ℚ) • E 0 1 ∧
      (N + C).det = -1/4 ∧ parallelSum N C = diagonal ![0, 0, 1, 1] := by
  have hd : (!![0, 1, 2/3, -1/6; 1, 0, -1/6, 2/3; 1, 1, 0, 1/2; 1, 1, 1/2, 0] : Matrix (Fin 4) (Fin 4) ℚ).det = -1/4 := by
    rw [Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Matrix.submatrix]
    norm_num
  intro N C
  have hS : N + C = !![0, 1, 2/3, -1/6; 1, 0, -1/6, 2/3; 1, 1, 0, 1/2; 1, 1, 1/2, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C] <;> norm_num
  have hinv : (N + C)⁻¹ = !![-1, 0, -1/3, 4/3; 0, -1, 4/3, -1/3; 2, 2, -2, 0; 2, 2, 0, -2] := by
    apply Matrix.inv_eq_left_inv
    rw [hS]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hN2 : N ^ 2 = !![0, 0, 0, 0; 1/2, 0, -1/6, -1/3; 1, 0, 0, 0; -1/2, 0, 0, 0] := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hN3 : N ^ 3 = !![0, 0, 0, 0; -1/2, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [pow_succ, hN2]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hC2 : C ^ 2 = !![0, 1/2, -1/3, -1/6; 0, 0, 0, 0; 0, -1/2, 0, 0; 0, 1, 0, 0] := by
    rw [pow_two]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hC3 : C ^ 3 = !![0, -1/2, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rw [pow_succ, hC2]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ, hN3]; ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [pow_succ, hC3]; ext i j; fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hN3]; ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single] <;> norm_num
  · rw [hC3]; ext i j; fin_cases i <;> fin_cases j <;> simp [E, Matrix.single] <;> norm_num
  · rw [hS, hd]
  · rw [parallelSum, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num


