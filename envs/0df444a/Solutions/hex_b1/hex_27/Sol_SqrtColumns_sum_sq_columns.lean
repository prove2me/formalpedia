-- Prove2me | solution 1 for SqrtColumns.sum_sq_columns
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:40:10.453804+00:00
-- url     : https://prove2.me/submissions/cb1730cc-35e7-46fc-a27e-a66287b9dba6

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

/-- The column norms of the square root sum to the trace. -/
theorem sum_sq_columns (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (∑ k : n, ∑ p : n, ‖(CFC.sqrt rho) p k‖ ^ 2) = rho.trace.re := by
  have hS : (CFC.sqrt rho).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg rho)
  have hsq : CFC.sqrt rho * (CFC.sqrt rho)ᴴ = rho := by
    rw [hS.isHermitian.eq, CFC.sqrt_mul_sqrt_self rho h.nonneg]
  conv_rhs => rw [← hsq]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [Complex.re_sum]
  have hin : ∀ p : n, (∑ k : n, (CFC.sqrt rho) p k * conj ((CFC.sqrt rho) p k)).re
      = ∑ k : n, ‖(CFC.sqrt rho) p k‖ ^ 2 := by
    intro p
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Complex.mul_conj']
    simp [← Complex.ofReal_pow]
  rw [Finset.sum_congr rfl (fun p (_ : p ∈ Finset.univ) => hin p)]
  exact Finset.sum_comm

end LIB


theorem solution {n : Type*} [Fintype n] [DecidableEq n]
    (rho : Matrix n n ℂ) (h : rho.PosSemidef) :
    (∑ k : n, ∑ p : n, ‖(CFC.sqrt rho) p k‖ ^ 2) = rho.trace.re :=
  LIB.sum_sq_columns rho h

end
