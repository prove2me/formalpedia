-- Prove2me | solution 1 for BN.mul_diagonal_mul_transpose_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:42:06.164272+00:00
-- url     : https://prove2.me/submissions/dfb8458b-1add-4c88-a0d0-5c607ba417bc

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    (U : Matrix n n ℝ) (d : n → ℝ) (a b : n) :
    (U * diagonal d * Uᵀ) a b = ∑ k, d k * U a k * U b k := by
  calc (U * diagonal d * Uᵀ) a b
      = ∑ k, (U * diagonal d) a k * Uᵀ k b := by rw [mul_apply]
    _ = ∑ k, (U a k * d k) * U b k := by simp [mul_diagonal, transpose_apply]
    _ = ∑ k, d k * U a k * U b k :=
        Finset.sum_congr rfl fun _ _ => by ring
end BN
