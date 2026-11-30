-- Prove2me | solution 1 for SYK.MatrixAnalysis.normalizedTrace_conjDiag_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:38:12.97881+00:00
-- url     : https://prove2.me/submissions/3779e615-cce5-4b99-b7fe-4dd4f0f1084a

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
section WordBounds
open scoped Nat
private theorem conjDiag_pow (H : Matrix n n 𝕜) (hH : H.IsHermitian) (ν : n → ℝ) (l : ℕ) :
    conjDiag H hH ν ^ l = conjDiag H hH (fun j => ν j ^ l) := by
  unfold conjDiag
  rw [← Unitary.conjStarAlgAut_apply (S := 𝕜), ← map_pow, Matrix.diagonal_pow,
    Unitary.conjStarAlgAut_apply]
  congr 3
  ext j
  simp
private theorem trace_conjDiag (H : Matrix n n 𝕜) (hH : H.IsHermitian) (ν : n → ℝ) :
    (conjDiag H hH ν).trace = ∑ j, (ν j : 𝕜) := by
  unfold conjDiag
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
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
theorem _root_.solution (H : Matrix n n 𝕜) (hH : H.IsHermitian) (ν : n → ℝ)
    (l : ℕ) :
    normalizedTrace (conjDiag H hH ν ^ l) =
      (((∑ j, ν j ^ l) / Fintype.card n : ℝ) : 𝕜) := by
  rw [conjDiag_pow, normalizedTrace, trace_conjDiag]
  push_cast
  ring
end SYK.MatrixAnalysis
