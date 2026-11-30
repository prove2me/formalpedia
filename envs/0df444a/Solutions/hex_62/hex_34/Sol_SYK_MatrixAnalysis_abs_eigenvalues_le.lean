-- Prove2me | solution 1 for SYK.MatrixAnalysis.abs_eigenvalues_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:14.895347+00:00
-- url     : https://prove2.me/submissions/be60267f-17fe-4ec1-a6b8-77a758a204a0

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_16.hex_28.Thm_SYK_MatrixAnalysis_normalizedTraceCLM_apply
public import Theorems.hex_6d.hex_75.Thm_SYK_MatrixAnalysis_normalizedTrace_one
public import Theorems.hex_d1.hex_e3.Thm_SYK_MatrixAnalysis_conjDiag_add_const
public import Theorems.hex_f1.hex_b0.Thm_SYK_MatrixAnalysis_toEuclideanLin_conj_diagonal_apply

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
section
open scoped ComplexOrder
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
private theorem norm_toContinuousLinearMap_toEuclideanLin (B : Matrix n n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin B)‖ = ‖B‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  rfl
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
open scoped Nat
namespace SYK.MatrixAnalysis
theorem _root_.solution (H : Matrix n n 𝕜) (hH : H.IsHermitian) (j : n) :
    |hH.eigenvalues j| ≤ ‖H‖ := by
  have hH0 : H = conjDiag H hH (fun j => hH.eigenvalues j + 0) := by
    rw [conjDiag_add_const]; simp
  have happ := toEuclideanLin_conj_diagonal_apply H hH
    (fun j => hH.eigenvalues j + 0) j
  unfold conjDiag at hH0
  rw [← hH0] at happ
  have hle := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin H)).le_opNorm
    (hH.eigenvectorBasis j)
  rw [norm_toContinuousLinearMap_toEuclideanLin, LinearMap.coe_toContinuousLinearMap', happ,
    norm_smul, OrthonormalBasis.norm_eq_one, mul_one, mul_one, RCLike.norm_ofReal,
    add_zero] at hle
  exact hle
end SYK.MatrixAnalysis
