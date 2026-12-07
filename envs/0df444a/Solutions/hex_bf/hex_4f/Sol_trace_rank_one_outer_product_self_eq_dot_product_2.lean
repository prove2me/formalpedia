-- Prove2me | solution 2 for trace_rank_one_outer_product_self_eq_dot_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:36:18.459566+00:00
-- url     : https://prove2.me/submissions/eddb4e2e-f360-40e7-adb1-48679e5d411d

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
open scoped BigOperators Matrix
theorem solution {d : Nat} (y : Fin d → Real) : Matrix.trace (Matrix.vecMulVec y y) = y ⬝ᵥ y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
