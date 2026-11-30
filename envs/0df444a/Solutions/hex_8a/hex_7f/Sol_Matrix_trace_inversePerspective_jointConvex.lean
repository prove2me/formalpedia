-- Prove2me | solution 1 for Matrix.trace_inversePerspective_jointConvex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:49.019007+00:00
-- url     : https://prove2.me/submissions/3a6aae38-bf59-44f5-bb46-8cf066791a11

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
import Theorems.hex_26.hex_69.Thm_Matrix_inversePerspective_jointConvex
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_04.hex_53.Thm_Matrix_traceRightMulLinearMap_mono_of_posSemidef
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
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
variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]
namespace Matrix
theorem _root_.solution
    {X : Matrix m m ℝ} (hX : X.PosSemidef)
    {B₁ B₂ : Matrix m k ℝ} {D₁ D₂ : Matrix k k ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let B := a • B₁ + b • B₂
    let D := a • D₁ + b • D₂
    trace (X * (B * D⁻¹ * Bᴴ)) ≤
      a * trace (X * (B₁ * D₁⁻¹ * B₁ᴴ)) +
        b * trace (X * (B₂ * D₂⁻¹ * B₂ᴴ)) := by
  intro B D
  have hpersp :=
    inversePerspective_jointConvex (m := m) (k := k)
      (B₁ := B₁) (B₂ := B₂) (D₁ := D₁) (D₂ := D₂) hD₁ hD₂ ha hb hab
  change B * D⁻¹ * Bᴴ ≤
      a • (B₁ * D₁⁻¹ * B₁ᴴ) + b • (B₂ * D₂⁻¹ * B₂ᴴ) at hpersp
  have htrace :=
    traceRightMulLinearMap_mono_of_posSemidef (X := X) hX hpersp
  simpa [traceRightMulLinearMap_apply, mul_add, mul_smul, trace_add, trace_smul] using htrace
end Matrix
