-- Prove2me | solution 1 for BN.posSemidef_hadamard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:06:51.824664+00:00
-- url     : https://prove2.me/submissions/3118dc96-01d4-4d65-8ce7-681f28c93ca1

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Theorems.hex_e2.hex_a6.Thm_BN_isHermitian_eq_sum_smul_vecMulVec
import Theorems.hex_17.hex_5c.Thm_BN_hadamard_vecMulVec_eq_diagonal_mul
import Theorems.hex_dd.hex_e0.Thm_BN_hadamard_sum
import Theorems.hex_22.hex_99.Thm_BN_posSemidef_diagonal_mul_mul_diagonal

set_option autoImplicit true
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
