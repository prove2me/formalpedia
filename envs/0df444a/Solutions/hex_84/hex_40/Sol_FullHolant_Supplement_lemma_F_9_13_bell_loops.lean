-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_13_bell_loops
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:20:31.570223+00:00
-- url     : https://prove2.me/submissions/21ca028a-ee4e-4e92-9274-a40805109213

import Mathlib

set_option autoImplicit false

theorem solution :
    -- self-loops on I and Y vanish
    (∑ a : Fin 2, ∑ b : Fin 2, !![(1 : ℂ), 0; 0, 1] a b * !![(0 : ℂ), 1; 1, 0] a b = 0) ∧
    (∑ a : Fin 2, ∑ b : Fin 2, !![(0 : ℂ), 1; -1, 0] a b * !![(0 : ℂ), 1; 1, 0] a b = 0) ∧
    -- two vertices sharing one edge collapse to an X edge, up to orientation signs
    (!![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] = !![(0 : ℂ), 1; 1, 0]) ∧
    (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] = !![(0 : ℂ), 1; 1, 0]) ∧
    (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * (!![(0 : ℂ), 1; -1, 0]).transpose =
      -!![(0 : ℂ), 1; 1, 0]) ∧
    ((!![(0 : ℂ), 1; -1, 0]).transpose * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] =
      -!![(0 : ℂ), 1; 1, 0]) ∧
    -- two vertices sharing both edges form a closed component of value ±2
    Matrix.trace (!![(1 : ℂ), 0; 0, 1] * !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, 1] *
      !![(0 : ℂ), 1; 1, 0]) = 2 ∧
    Matrix.trace (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * !![(0 : ℂ), 1; -1, 0] *
      !![(0 : ℂ), 1; 1, 0]) = 2 ∧
    Matrix.trace (!![(0 : ℂ), 1; -1, 0] * !![(0 : ℂ), 1; 1, 0] * (!![(0 : ℂ), 1; -1, 0]).transpose *
      !![(0 : ℂ), 1; 1, 0]) = -2 := by
  have hT : (!![(0 : ℂ), 1; -1, 0]).transpose = !![0, -1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Fin.sum_univ_two, Matrix.trace_fin_two, ← Matrix.ext_iff,
      Fin.forall_fin_two] <;> norm_num
