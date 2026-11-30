-- Prove2me | solution 1 for SYK.MatrixAnalysis.norm_normalizedTrace_mul_exp_hermitian_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:52.877603+00:00
-- url     : https://prove2.me/submissions/0734a5b9-2a76-4611-864f-dd528cb96bd9

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Theorems.hex_7a.hex_b1.Thm_SYK_MatrixAnalysis_norm_trace_mul_exp_hermitian_le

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
theorem _root_.solution (A B : Matrix n n 𝕜)
    (hA : A.IsHermitian) :
    ‖normalizedTrace (B * NormedSpace.exp A)‖ ≤
      ‖B‖ * ‖normalizedTrace (NormedSpace.exp A)‖ := by
  have h := norm_trace_mul_exp_hermitian_le A B hA
  calc
    ‖normalizedTrace (B * NormedSpace.exp A)‖ =
        ‖(Fintype.card n : 𝕜)⁻¹‖ * ‖(B * NormedSpace.exp A).trace‖ := by
      rw [normalizedTrace, norm_mul]
    _ ≤ ‖(Fintype.card n : 𝕜)⁻¹‖ *
        (‖B‖ * ‖(NormedSpace.exp A).trace‖) :=
      mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖B‖ * ‖normalizedTrace (NormedSpace.exp A)‖ := by
      rw [normalizedTrace, norm_mul]
      ring
end SYK.MatrixAnalysis
