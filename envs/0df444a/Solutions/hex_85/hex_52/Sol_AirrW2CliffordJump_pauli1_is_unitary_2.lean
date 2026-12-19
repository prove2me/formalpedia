-- Prove2me | solution 2 for AirrW2CliffordJump.pauli1_is_unitary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-18T18:59:23.740068+00:00
-- url     : https://prove2.me/submissions/6998bdf5-f48d-45c9-b224-934d81bdbc78

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_9c.Def_AirrW2CliffordJump

open Matrix
open AirrW2CliffordJump

theorem solution (k : Fin 4) : IsUnitary (pauli1 k) := by
  fin_cases k <;> (
    unfold IsUnitary pauli1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  )
