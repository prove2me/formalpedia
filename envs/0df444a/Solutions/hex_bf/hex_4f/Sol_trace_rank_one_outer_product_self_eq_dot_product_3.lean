-- Prove2me | solution 3 for trace_rank_one_outer_product_self_eq_dot_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:27.753749+00:00
-- url     : https://prove2.me/submissions/fbe4997a-0b1c-4a3c-a3d5-17c2eb80e38c

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
open scoped BigOperators Matrix
theorem solution {d : Nat} (y : Fin d → Real) : Matrix.trace (Matrix.vecMulVec y y) = y ⬝ᵥ y := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
