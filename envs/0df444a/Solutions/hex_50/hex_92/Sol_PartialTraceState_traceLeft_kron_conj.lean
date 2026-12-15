-- Prove2me | solution 1 for PartialTraceState.traceLeft_kron_conj
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:47:49.855967+00:00
-- url     : https://prove2.me/submissions/e3d38efd-f9be-4d2f-9721-1314083fdd03

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement

open scoped Kronecker ComplexOrder Matrix

open QAlgorithms

noncomputable section

namespace PT

theorem kron_eq {A B : Type*} (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    Matrix.kronecker U V = U ⊗ₖ V := rfl

/-- The single-entry matrix used to read one entry of a partial trace as a trace. -/
def unitCell {B : Type*} [DecidableEq B] (y y' : B) : Matrix B B ℂ :=
  Matrix.of fun b b' => (if b = y' then (1 : ℂ) else 0) * (if b' = y then (1 : ℂ) else 0)

theorem traceLeft_eq_trace {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix (A × B) (A × B) ℂ) (y y' : B) :
    traceLeft N y y' = (N * Matrix.kronecker (1 : Matrix A A ℂ) (unitCell y y')).trace := by
  classical
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply, unitCell,
    Fintype.sum_prod_type, traceLeft]

end PT

theorem solution {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U * Uᴴ = 1) (M : Matrix (A × B) (A × B) ℂ) :
    traceLeft ((Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ * M
        * Matrix.kronecker U (1 : Matrix B B ℂ)) = traceLeft M := by
  classical
  ext y y'
  rw [PT.traceLeft_eq_trace, PT.traceLeft_eq_trace]
  set K : Matrix (A × B) (A × B) ℂ := Matrix.kronecker (1 : Matrix A A ℂ) (PT.unitCell y y')
    with hK
  set Bm : Matrix (A × B) (A × B) ℂ := Matrix.kronecker U (1 : Matrix B B ℂ) with hBm
  have hBK : Bm * K * Bmᴴ = K := by
    rw [hBm, hK, PT.kron_eq, PT.kron_eq, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one, hU]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hBK]

end
