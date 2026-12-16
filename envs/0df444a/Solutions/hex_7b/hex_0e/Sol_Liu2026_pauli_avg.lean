-- Prove2me | solution 1 for Liu2026.pauli_avg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:26:15.986782+00:00
-- url     : https://prove2.me/submissions/3d4054db-cc7a-4db1-bebf-4e718a826327

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (K : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ u, U4 u * K * (U4 u)ᴴ = (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      K + σ1 * K * σ1 + σ2 * K * σ2 + σ3 * K * σ3 =
        (2 * K.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, U4, σ1, σ2, σ3, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.trace_fin_two, Matrix.vecMul, dotProduct]
  all_goals (try ring_nf)
  all_goals (try simp [Complex.I_sq])
  all_goals (try ring_nf)
  all_goals (try ring)

end Liu2026

