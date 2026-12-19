-- Prove2me | solution 1 for CVQKD.Resolution.abs_det_matrixSandwichCLM_real
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:55.444081+00:00
-- url     : https://prove2.me/submissions/a5f844c9-1703-4c8f-925d-48b0690ec930

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c7.hex_e3.Def_CVQKD_Resolution_MatrixJacobian
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
namespace CVQKD.Resolution
open CVQKD.Fock

/-- The exact Kronecker coordinate matrix of H ↦ LHR; R is transposed, not adjointed. -/
private theorem matrixSandwich_vec (L R : ParameterMatrix) :
    matrixVecEquiv.toLinearMap ∘ₗ matrixSandwich L R ∘ₗ matrixVecEquiv.symm.toLinearMap =
      Matrix.toLin' (Rᵀ ⊗ₖ L) := by
  apply LinearMap.ext
  intro v
  have h := Matrix.kronecker_mulVec_vec L (matrixVecEquiv.symm v) Rᵀ
  simpa only [Matrix.transpose_transpose, LinearMap.comp_apply,
    LinearEquiv.coe_coe, matrixSandwich_apply, matrixVecEquiv_apply,
    Matrix.toLin'_apply, ← matrixVecEquiv_apply, LinearEquiv.apply_symm_apply] using h.symm

/-- Literal complex determinant, valid even for singular left/right factors. -/
private theorem det_matrixSandwich (L R : ParameterMatrix) :
    (matrixSandwich L R).det = L.det^2 * R.det^2 := by
  rw [← LinearMap.det_conj (matrixSandwich L R) matrixVecEquiv,
    matrixSandwich_vec, LinearMap.det_toLin', Matrix.det_kronecker, Matrix.det_transpose]
  simp [mul_comm]

/-- Complex-to-real determinant conversion uses the actual restriction of scalars. -/
private theorem det_matrixSandwich_real (L R : ParameterMatrix) :
    ((matrixSandwich L R).restrictScalars ℝ).det =
      Complex.normSq (L.det^2 * R.det^2) := by
  rw [LinearMap.det_restrictScalars, det_matrixSandwich, Algebra.norm_complex_eq]
  rfl

/-- Exact real absolute Jacobian in ordinary entry coordinates. -/
private theorem abs_det_matrixSandwich_real (L R : ParameterMatrix) :
    |((matrixSandwich L R).restrictScalars ℝ).det| = ‖L.det‖^4 * ‖R.det‖^4 := by
  rw [det_matrixSandwich_real, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, norm_mul, norm_pow, norm_pow]
  ring
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open Matrix MeasureTheory
open scoped Kronecker CVQKD.Resolution Matrix.Norms.Elementwise
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (L R : ParameterMatrix) :
    |((matrixSandwichCLM L R).restrictScalars ℝ).det| = ‖L.det‖^4 * ‖R.det‖^4 := by
  exact abs_det_matrixSandwich_real L R
