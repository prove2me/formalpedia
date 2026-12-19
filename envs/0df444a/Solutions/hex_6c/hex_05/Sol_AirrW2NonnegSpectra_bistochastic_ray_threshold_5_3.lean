-- Prove2me | solution 1 for AirrW2NonnegSpectra.bistochastic_ray_threshold_5_3
-- status  : ACCEPTED   (disprove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:04:45.023607+00:00
-- url     : https://prove2.me/submissions/7906cc7e-4806-4b1f-9a74-2aa503e81c5a

import Mathlib
import Definitions.hex_04.hex_2b.Def_AirrW2NonnegSpectra
set_option autoImplicit false
open Matrix Polynomial Finset
open AirrW2NonnegSpectra
namespace BisDis
noncomputable def S0 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![3/7, 1/7, 1/7, 1/7, 1/7;
     1/7, 3/7, 1/7, 1/7, 1/7;
     1/7, 1/7, 3/7, 1/7, 1/7;
     1/7, 1/7, 1/7, 1/14, 1/2;
     1/7, 1/7, 1/7, 1/2, 1/14]

theorem spec0 : HasSpectrum ((3 + (-10:ℝ)) • S0) (ray5 (-10)) := by
  unfold HasSpectrum
  rw [Matrix.charpoly, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, S0, Matrix.charmatrix_apply, Fin.succAbove, ray5,
    Matrix.of_apply]
  apply Polynomial.funext
  intro r
  simp [Polynomial.eval_prod, Fin.prod_univ_succ]
  ring

theorem bis0 : IsSymBistochastic S0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [S0] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [S0]
  · intro i
    fin_cases i <;> simp [S0, Fin.sum_univ_succ] <;> norm_num
end BisDis

theorem solution : ¬ (∀ t : ℝ, t < 5 / 3 →
    ¬ ∃ S : Matrix (Fin 5) (Fin 5) ℝ,
      IsSymBistochastic S ∧ HasSpectrum ((3 + t) • S) (ray5 t)) := by
  intro h
  exact h (-10) (by norm_num) ⟨BisDis.S0, BisDis.bis0, BisDis.spec0⟩

