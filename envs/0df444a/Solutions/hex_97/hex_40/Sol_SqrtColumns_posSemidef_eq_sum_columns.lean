-- Prove2me | solution 1 for SqrtColumns.posSemidef_eq_sum_columns
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:40:09.713683+00:00
-- url     : https://prove2.me/submissions/c88d4d9f-87c2-452a-9b8b-77d918eb8db6

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34

set_option autoImplicit false

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal

noncomputable section

namespace LIB

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Columns of the square root decompose a positive semidefinite matrix into pure terms.** -/
theorem posSemidef_eq_sum_columns (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    rho = ∑ k : n, (Matrix.of fun p q =>
      (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) q k) : Matrix n n ℂ) := by
  have hS : (CFC.sqrt rho).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho)
  have hsq : CFC.sqrt rho * (CFC.sqrt rho)ᴴ = rho := by
    rw [hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self rho h.nonneg]
  ext p q
  have hL : rho p q = ∑ k : n, (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) q k) := by
    conv_lhs => rw [← hsq]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hL, Matrix.sum_apply]
  exact Finset.sum_congr rfl (fun k _ => by rw [Matrix.of_apply])

end LIB


theorem solution {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    rho = ∑ k : n, (Matrix.of fun p q =>
      (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) q k) : Matrix n n ℂ) :=
  LIB.posSemidef_eq_sum_columns rho h

end
