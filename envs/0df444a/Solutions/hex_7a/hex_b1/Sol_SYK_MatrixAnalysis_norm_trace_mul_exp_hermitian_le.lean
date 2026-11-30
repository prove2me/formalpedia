-- Prove2me | solution 1 for SYK.MatrixAnalysis.norm_trace_mul_exp_hermitian_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:01.821145+00:00
-- url     : https://prove2.me/submissions/3b880471-e40c-4124-97a1-88fad0bb04c2

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_ce.hex_a4.Thm_SYK_MatrixAnalysis_PositiveTrace_norm_trace_comp_positive_le_norm_trace
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
attribute [local simp] SYK.MatrixAnalysis.normalizedTraceCLM_apply
attribute [local simp] SYK.MatrixAnalysis.normalizedTrace_one
section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
namespace SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SYK.MatrixAnalysis.PositiveTrace
open scoped Matrix.Norms.L2Operator
namespace SYK.MatrixAnalysis.ExpAux
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
private theorem exp_smul_spectral (H : Matrix n n 𝕜) (hH : H.IsHermitian) (β : ℝ) :
    NormedSpace.exp (β • H) =
      (↑hH.eigenvectorUnitary : Matrix n n 𝕜) *
        Matrix.diagonal (fun j => (Real.exp (β * hH.eigenvalues j) : 𝕜)) *
          star (↑hH.eigenvectorUnitary : Matrix n n 𝕜) := by
  conv_lhs => rw [hH.spectral_theorem, Unitary.conjStarAlgAut_apply]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  have hstar : star (↑hH.eigenvectorUnitary : Matrix n n 𝕜) =
      (↑hH.eigenvectorUnitary : Matrix n n 𝕜)⁻¹ :=
    (Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self hH.eigenvectorUnitary)).symm
  rw [hstar, Matrix.exp_conj _ _ Unitary.isUnit_coe, ← hstar]
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal]
  have hdiag : Matrix.diagonal (NormedSpace.exp (β • RCLike.ofReal ∘ hH.eigenvalues)) =
      Matrix.diagonal (fun j => (Real.exp (β * hH.eigenvalues j) : 𝕜)) := by
    congr 1
    funext j
    rw [Pi.coe_exp]
    simp only [Pi.smul_apply, Function.comp_apply]
    rw [RCLike.real_smul_ofReal, ← RCLike.ofReal_mul]
    change NormedSpace.exp ((β * hH.eigenvalues j : ℝ) : 𝕜) =
      (Real.exp (β * hH.eigenvalues j) : 𝕜)
    simpa only [RCLike.ofReal_alg, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.map_exp (algebraMap ℝ 𝕜) (continuous_algebraMap ℝ 𝕜)
        (β * hH.eigenvalues j)).symm
  rw [hdiag]
section
open scoped ComplexOrder
private theorem exp_smul_posSemidef (H : Matrix n n 𝕜) (hH : H.IsHermitian) (β : ℝ) :
    (NormedSpace.exp (β • H)).PosSemidef := by
  rw [exp_smul_spectral H hH β]
  have hU : IsUnit (↑hH.eigenvectorUnitary : Matrix n n 𝕜) := Unitary.isUnit_coe
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff hU]
  rw [Matrix.posSemidef_diagonal_iff]
  exact fun i => RCLike.ofReal_nonneg.mpr (Real.exp_pos _).le
end
end SYK.MatrixAnalysis.ExpAux
namespace SYK.MatrixAnalysis.SVDAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
open Polynomial
end SYK.MatrixAnalysis.SVDAux
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
namespace SYK.MatrixAnalysis
namespace Schatten
variable {𝕜 E : Type*}
  [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end Schatten
namespace SchattenAux
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
end SchattenAux
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
end
section
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
private theorem toEuclideanLin_mul' (A B : Matrix n n 𝕜) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.toLin_mul _ (EuclideanSpace.basisFun n 𝕜).toBasis]
private theorem norm_toContinuousLinearMap_toEuclideanLin (B : Matrix n n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ = ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  rfl
private theorem trace_eq_trace_toEuclideanLin (A : Matrix n n 𝕜) :
    A.trace = LinearMap.trace 𝕜 (EuclideanSpace 𝕜 n) (Matrix.toEuclideanLin A) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace 𝕜 (EuclideanSpace.basisFun n 𝕜).toBasis,
    LinearMap.toMatrix_toLin]
section WordBounds
open scoped Nat
section
open scoped ComplexOrder
end
end WordBounds
end
end SYK.MatrixAnalysis
end
end
end

set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
namespace SYK.MatrixAnalysis
theorem _root_.solution (A B : Matrix n n 𝕜) (hA : A.IsHermitian) :
    ‖(B * NormedSpace.exp A).trace‖ ≤ ‖B‖ * ‖(NormedSpace.exp A).trace‖ := by
  let P := Matrix.toEuclideanLin (NormedSpace.exp A)
  have hP : P.IsPositive := by
    dsimp [P]
    simpa only [one_smul] using
      Matrix.isPositive_toEuclideanLin_iff.mpr (ExpAux.exp_smul_posSemidef A hA 1)
  have h := PositiveTrace.norm_trace_comp_positive_le_norm_trace
    P (Matrix.toEuclideanLin B) hP
  simpa only [P, ← toEuclideanLin_mul', ← trace_eq_trace_toEuclideanLin,
    norm_toContinuousLinearMap_toEuclideanLin] using h
end SYK.MatrixAnalysis
