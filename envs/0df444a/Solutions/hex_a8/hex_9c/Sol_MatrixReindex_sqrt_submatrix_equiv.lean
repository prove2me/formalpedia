-- Prove2me | solution 1 for MatrixReindex.sqrt_submatrix_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T02:19:52.488088+00:00
-- url     : https://prove2.me/submissions/27dcc3ce-1ee7-4973-87da-929914974b68

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation

noncomputable section
open QAlgorithms
open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder NNReal

namespace LIBRX
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Bridge from the mission's `cfc Real.sqrt` to Mathlib's `CFC.sqrt`. -/
theorem cfc_sqrt_eq (X : Matrix n n ℂ) (hX : X.PosSemidef) :
    cfc Real.sqrt X = CFC.sqrt X := by
  have h : (0 : Matrix n n ℂ) ≤ X := hX.nonneg
  have e : cfc Real.sqrt X = cfc (fun x : ℝ => ((NNReal.sqrt x.toNNReal : ℝ≥0) : ℝ)) X := by
    refine cfc_congr ?_
    intro x hx
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg h hx
    simp only []
    rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]
  rw [e, ← cfc_nnreal_eq_real NNReal.sqrt X h, ← CFC.sqrt_eq_cfc]

/-- Reindexing a matrix by an equivalence permutes the diagonal, so the trace is unchanged. -/
theorem trace_submatrix_equiv (A : Matrix n n ℂ) (e : m ≃ n) :
    (A.submatrix e e).trace = A.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun j => A j j)

/-- The positive semidefinite square root commutes with reindexing. -/
theorem sqrt_submatrix_equiv (A : Matrix n n ℂ) (hA : A.PosSemidef) (e : m ≃ n) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e := by
  have hS : (CFC.sqrt A).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsub : ((CFC.sqrt A).submatrix e e).PosSemidef :=
    (Matrix.posSemidef_submatrix_equiv e).mpr hS
  refine CFC.sqrt_unique ?_ hsub.nonneg
  rw [Matrix.submatrix_mul_equiv (CFC.sqrt A) (CFC.sqrt A) e e e,
    CFC.sqrt_mul_sqrt_self A hA.nonneg]

/-- **The trace norm is invariant under reindexing by an equivalence.** -/
theorem traceNorm_submatrix_equiv (M : Matrix n n ℂ) (e : m ≃ n) :
    QAlgorithms.traceNorm (M.submatrix e e) = QAlgorithms.traceNorm M := by
  have hcj : (M.submatrix e e)ᴴ = Mᴴ.submatrix e e := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hmul : (M.submatrix e e)ᴴ * (M.submatrix e e) = (Mᴴ * M).submatrix e e := by
    rw [hcj, Matrix.submatrix_mul_equiv Mᴴ M e e e]
  have hA : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  rw [QAlgorithms.traceNorm, QAlgorithms.traceNorm, hmul,
    cfc_sqrt_eq _ ((Matrix.posSemidef_submatrix_equiv e).mpr hA),
    cfc_sqrt_eq _ hA, sqrt_submatrix_equiv _ hA e, trace_submatrix_equiv]

end LIBRX

theorem solution {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosSemidef) (e : m ≃ n) :
    CFC.sqrt (A.submatrix e e) = (CFC.sqrt A).submatrix e e :=
  LIBRX.sqrt_submatrix_equiv A hA e

end
