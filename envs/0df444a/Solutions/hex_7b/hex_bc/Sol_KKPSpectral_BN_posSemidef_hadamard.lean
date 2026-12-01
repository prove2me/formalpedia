-- Prove2me | solution 1 for KKPSpectral.BN.posSemidef_hadamard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:50:31.843154+00:00
-- url     : https://prove2.me/submissions/39d0121e-6edc-4e94-b231-04133b74811b

module
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Theorems.hex_79.hex_78.Thm_KKPSpectral_BN_isHermitian_eq_sum_smul_vecMulVec
public import Theorems.hex_7c.hex_d9.Thm_KKPSpectral_BN_hadamard_vecMulVec_eq_diagonal_mul
public import Theorems.hex_52.hex_33.Thm_KKPSpectral_BN_hadamard_sum
public import Theorems.hex_9e.hex_1a.Thm_KKPSpectral_BN_posSemidef_diagonal_mul_mul_diagonal

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
open scoped Matrix
variable {m n : Type*}
namespace BN
theorem _root_.solution [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (X ⊙ Y).PosSemidef := by
  rw [isHermitian_eq_sum_smul_vecMulVec hX.isHermitian, hadamard_sum]
  simp_rw [smul_hadamard, hadamard_vecMulVec_eq_diagonal_mul]
  exact posSemidef_sum _ fun k _ =>
    (posSemidef_diagonal_mul_mul_diagonal hY _).smul (hX.eigenvalues_nonneg k)
end BN
