-- Prove2me | solution 1 for Cao2026.d5_ds
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:04:19.677913+00:00
-- url     : https://prove2.me/submissions/2e8b4ba4-2dd5-4b8e-bbe0-3a9e5023650e

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib
open Cao2026

open Polynomial Matrix in
theorem solution : D5 ∈ doublyStochastic ℝ (Fin 5) := by
  rw [mem_doublyStochastic]
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [D5] <;> norm_num
  · ext i; fin_cases i <;> simp [D5, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> norm_num
  · ext j; fin_cases j <;> simp [D5, Matrix.vecMul, dotProduct, Fin.sum_univ_five] <;> norm_num


