-- Prove2me | solution 1 for Golovanov2026ParallelSum.example_two_thirds_path
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:11:05.258146+00:00
-- url     : https://prove2.me/submissions/b4911d02-9840-413b-9a7f-a0c5cd7b1b77

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib
open Golovanov2026ParallelSum

open Matrix

theorem solution :
    let N : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let C : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 1, 0, 0]
    let X : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 1; 1, 0, 0]
    (N + C)⁻¹ = !![0, 0, 1; 1/2, 0, 0; 0, 1, 0] ∧ parallelSum N C = (1/2 : ℂ) • E 0 1 ∧
      ∀ ε : ℂ, (N + ε • X) * (N + C)⁻¹ * (C - ε • X) =
          !![0, 1/2, 0; 0, 0, -ε - ε ^ 2; ε - ε ^ 2, 0, 0] ∧
        (∀ l : ℂ, (l • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            (N + ε • X) * (N + C)⁻¹ * (C - ε • X)).det = l ^ 3 + (ε ^ 2 - ε ^ 4) / 2) ∧
        (N + ε • X).det = ε * (1 + ε) ∧ (C - ε • X).det = ε * (ε - 1) := by
  intro N C X
  have hinv : (N + C)⁻¹ = !![0, 0, 1; 1/2, 0, 0; 0, 1, 0] := by
    apply Matrix.inv_eq_left_inv
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  have hP : ∀ ε : ℂ, (N + ε • X) * (N + C)⁻¹ * (C - ε • X) =
          !![0, 1/2, 0; 0, 0, -ε - ε ^ 2; ε - ε ^ 2, 0, 0] := by
    intro ε; rw [hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, X, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  refine ⟨hinv, ?_, fun ε => ⟨hP ε, fun l => ?_, ?_, ?_⟩⟩
  · rw [parallelSum, hinv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, C, E, Matrix.single, Matrix.mul_apply, Fin.sum_univ_succ]
  · rw [hP ε, Matrix.det_fin_three]; simp; ring
  · rw [Matrix.det_fin_three]; simp [N, X]; ring
  · rw [Matrix.det_fin_three]; simp [C, X]; ring


