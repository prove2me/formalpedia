-- Prove2me | solution 1 for KKPSpectral.BN.isHermitian_eq_sum_smul_vecMulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:49:45.585021+00:00
-- url     : https://prove2.me/submissions/b028a114-d696-4aea-a29f-099517b266d2

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_45.hex_19.Thm_KKPSpectral_BN_mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    A = ∑ k, hA.eigenvalues k •
      vecMulVec ((hA.eigenvectorUnitary : Matrix n n ℝ).col k)
        ((hA.eigenvectorUnitary : Matrix n n ℝ).col k) := by
  conv_lhs => rw [hA.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp]
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact mul_diagonal_mul_transpose_eq_sum_smul_vecMulVec _ _
end BN
