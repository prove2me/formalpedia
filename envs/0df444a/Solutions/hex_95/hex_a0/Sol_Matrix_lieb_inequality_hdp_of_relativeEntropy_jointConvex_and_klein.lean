-- Prove2me | solution 1 for Matrix.lieb_inequality_hdp_of_relativeEntropy_jointConvex_and_klein
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:21.812206+00:00
-- url     : https://prove2.me/submissions/24d27c30-8856-41d7-9049-414427fc5871

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Theorems.hex_1c.hex_c4.Thm_Matrix_positiveDefiniteSymmetricMatrices_convex
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_78.hex_f7.Thm_Matrix_exp_posDef_of_isHermitian
import Theorems.hex_fc.hex_65.Thm_Matrix_liebTraceFunction_gibbs_upper_of_klein
import Theorems.hex_70.hex_e8.Thm_Matrix_traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul
import Theorems.hex_44.hex_66.Thm_Matrix_singularValues_toEuclideanLin
attribute [local simp] Matrix.singularValues_toEuclideanLin


attribute [local simp] Matrix.traceRightMulLinearMap_apply
attribute [local simp] Matrix.matrixEntryContinuousLinearMap_apply

set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    (H : Matrix n n ℝ)
    (hjconv : ∀ ⦃A₁ A₂ B₁ B₂ : Matrix n n ℝ⦄,
      A₁.PosDef → A₂.PosDef → B₁.PosDef → B₂.PosDef →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        let A := a • A₁ + b • A₂
        let B := a • B₁ + b • B₂
        traceMatrixRelativeEntropy A B ≤
          a * traceMatrixRelativeEntropy A₁ B₁ +
            b * traceMatrixRelativeEntropy A₂ B₂)
    (hklein : ∀ ⦃A B : Matrix n n ℝ⦄, A.PosDef → B.PosDef →
      trace (A - B) ≤ traceMatrixRelativeEntropy A B) :
    lieb_inequality_hdp H := by
  intro hH
  refine ⟨positiveDefiniteSymmetricMatrices_convex, ?_⟩
  intro X₁ hX₁ X₂ hX₂ a b ha hb hab
  let X : Matrix n n ℝ := a • X₁ + b • X₂
  let A₁ : Matrix n n ℝ := exp (H + CFC.log X₁)
  let A₂ : Matrix n n ℝ := exp (H + CFC.log X₂)
  let A : Matrix n n ℝ := a • A₁ + b • A₂
  have hlogX₁ : (CFC.log X₁).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X₁) from IsSelfAdjoint.log).isHermitian
  have hlogX₂ : (CFC.log X₂).IsHermitian :=
    (show IsSelfAdjoint (CFC.log X₂) from IsSelfAdjoint.log).isHermitian
  have hA₁ : A₁.PosDef := by
    simpa [A₁] using exp_posDef_of_isHermitian (hH.add hlogX₁)
  have hA₂ : A₂.PosDef := by
    simpa [A₂] using exp_posDef_of_isHermitian (hH.add hlogX₂)
  have hA : A.PosDef := by
    exact positiveDefiniteSymmetricMatrices_convex hA₁ hA₂ ha hb hab
  have hX : X.PosDef := by
    exact positiveDefiniteSymmetricMatrices_convex hX₁ hX₂ ha hb hab
  have hupper :
      trace (A * H) + trace A - traceMatrixRelativeEntropy A X ≤
        liebTraceFunction H X :=
    liebTraceFunction_gibbs_upper_of_klein hklein hH hA
  have hconv :
      traceMatrixRelativeEntropy A X ≤
        a * traceMatrixRelativeEntropy A₁ X₁ +
          b * traceMatrixRelativeEntropy A₂ X₂ := by
    simpa [A, X] using
      (hjconv hA₁ hA₂ hX₁ hX₂ ha hb hab)
  have hD₁ : traceMatrixRelativeEntropy A₁ X₁ = trace (A₁ * H) := by
    simpa [A₁] using
      traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul (H := H) (X := X₁) hH
  have hD₂ : traceMatrixRelativeEntropy A₂ X₂ = trace (A₂ * H) := by
    simpa [A₂] using
      traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul (H := H) (X := X₂) hH
  have htraceH : trace (A * H) =
      a * trace (A₁ * H) + b * trace (A₂ * H) := by
    simp [A, add_mul, trace_add, trace_smul]
  have htraceA : trace A = a * trace A₁ + b * trace A₂ := by
    simp [A, trace_add, trace_smul]
  have hleft :
      a * liebTraceFunction H X₁ + b * liebTraceFunction H X₂ =
        a * trace A₁ + b * trace A₂ := by
    simp [liebTraceFunction, A₁, A₂]
  have hexpr :
      a * liebTraceFunction H X₁ + b * liebTraceFunction H X₂ ≤
        trace (A * H) + trace A - traceMatrixRelativeEntropy A X := by
    rw [hleft, htraceH, htraceA]
    nlinarith
  exact hexpr.trans hupper
end Matrix
