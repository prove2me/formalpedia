-- Prove2me | solution 1 for Matrix.trace_sub_posDef_spectral_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:05.426482+00:00
-- url     : https://prove2.me/submissions/46af1b44-a129-490e-ae03-eaf19a06d059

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
import Theorems.hex_94.hex_cb.Thm_Matrix_traceRightMulLinearMap_apply
import Theorems.hex_f4.hex_c3.Thm_Matrix_matrixEntryContinuousLinearMap_apply
import Theorems.hex_25.hex_ec.Thm_Matrix_unitaryGroup_sum_sq_row
import Theorems.hex_3c.hex_35.Thm_Matrix_unitaryGroup_sum_sq_col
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
variable {n : Type*} [Fintype n] [DecidableEq n]
namespace Matrix
theorem _root_.solution
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let U := hA.isHermitian.eigenvectorUnitary
    let V := hB.isHermitian.eigenvectorUnitary
    let d := hA.isHermitian.eigenvalues
    let e := hB.isHermitian.eigenvalues
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    trace (A - B) = ∑ i, ∑ j, (C i j) ^ 2 * (d i - e j) := by
  intro U V d e C
  let CU : unitaryGroup n ℝ := star U * V
  have hCU : (CU : Matrix n n ℝ) = C := by
    simp [CU, C, U, V]
  have hrow : ∀ i, ∑ j, (C i j) ^ 2 = 1 := by
    intro i
    simpa [hCU] using unitaryGroup_sum_sq_row CU i
  have hcol : ∀ j, ∑ i, (C i j) ^ 2 = 1 := by
    intro j
    simpa [hCU] using unitaryGroup_sum_sq_col CU j
  have hfirst : ∑ i, d i = ∑ i, ∑ j, (C i j) ^ 2 * d i := by
    calc
      ∑ i, d i = ∑ i, (∑ j, (C i j) ^ 2) * d i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hrow i, one_mul]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * d i := by
        simp [Finset.sum_mul]
  have hsecond : ∑ j, e j = ∑ i, ∑ j, (C i j) ^ 2 * e j := by
    calc
      ∑ j, e j = ∑ j, (∑ i, (C i j) ^ 2) * e j := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [hcol j, one_mul]
      _ = ∑ j, ∑ i, (C i j) ^ 2 * e j := by
        simp [Finset.sum_mul]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * e j := by
        rw [Finset.sum_comm]
  calc
    trace (A - B) = trace A - trace B := by
      rw [trace_sub]
    _ = ∑ i, d i - ∑ j, e j := by
      rw [hA.isHermitian.trace_eq_sum_eigenvalues, hB.isHermitian.trace_eq_sum_eigenvalues]
      simp [d, e]
    _ = ∑ i, ∑ j, (C i j) ^ 2 * (d i - e j) := by
      rw [hfirst, hsecond]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring
end Matrix
