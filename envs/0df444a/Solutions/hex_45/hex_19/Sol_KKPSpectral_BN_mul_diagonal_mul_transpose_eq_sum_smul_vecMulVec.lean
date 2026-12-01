-- Prove2me | solution 1 for KKPSpectral.BN.mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:03.765343+00:00
-- url     : https://prove2.me/submissions/213c4f8a-de6c-4f11-a83e-964cf4db5c0a

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
public import Theorems.hex_fa.hex_1a.Thm_KKPSpectral_BN_mul_diagonal_mul_transpose_apply
attribute [local simp] BN.posPart_apply

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution
    [Fintype n] [DecidableEq n] (U : Matrix n n ℝ) (d : n → ℝ) :
    U * diagonal d * Uᵀ =
      ∑ k, d k • vecMulVec (U.col k) (U.col k) := by
  ext a b
  rw [mul_diagonal_mul_transpose_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [smul_eq_mul, vecMulVec_apply, col_apply, mul_assoc]
end BN
