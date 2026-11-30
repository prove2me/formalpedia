-- Prove2me | solution 1 for BN.mul_transpose_eq_sum_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:04.764216+00:00
-- url     : https://prove2.me/submissions/1a98b0a3-b5d9-4463-9708-4baf44de873c

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic

set_option autoImplicit true
open Matrix
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n]
namespace BN
theorem _root_.solution {r : Type*} [Fintype r] (A : Matrix n r ℝ) :
    A * Aᵀ = ∑ a, vecMulVec (A.col a) (A.col a) := by
  ext i j
  simp [mul_apply, transpose_apply, Matrix.sum_apply, vecMulVec_apply, col_apply]
end BN
