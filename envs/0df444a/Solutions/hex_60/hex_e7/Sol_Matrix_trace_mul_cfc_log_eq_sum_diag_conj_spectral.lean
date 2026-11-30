-- Prove2me | solution 1 for Matrix.trace_mul_cfc_log_eq_sum_diag_conj_spectral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:37.771867+00:00
-- url     : https://prove2.me/submissions/bcdfd115-927b-402c-be31-75b826db3ad3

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
import Theorems.hex_c2.hex_77.Thm_Matrix_cfc_log_eq_spectral
import Theorems.hex_9c.hex_21.Thm_Matrix_trace_mul_diagonal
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
    (A B : Matrix n n ℝ) (hB : B.IsHermitian) :
    trace (A * CFC.log B) =
      ∑ i, (star (hB.eigenvectorUnitary : Matrix n n ℝ) * A *
          (hB.eigenvectorUnitary : Matrix n n ℝ)) i i *
        Real.log (hB.eigenvalues i) := by
  let U := hB.eigenvectorUnitary
  let L : Matrix n n ℝ := diagonal (fun i => Real.log (hB.eigenvalues i))
  have hlog : CFC.log B = Unitary.conjStarAlgAut ℝ _ U L := by
    simpa [U, L] using cfc_log_eq_spectral hB
  calc
    trace (A * CFC.log B) =
        trace (A * Unitary.conjStarAlgAut ℝ _ U L) := by
      rw [hlog]
    _ = trace ((star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) * L) := by
      simp only [Unitary.conjStarAlgAut_apply]
      rw [show A * (↑U * L * star ↑U) = A * ↑U * L * star ↑U by
        simp [Matrix.mul_assoc]]
      rw [trace_mul_comm (A * (U : Matrix n n ℝ) * L) (star (U : Matrix n n ℝ))]
      simp [Matrix.mul_assoc]
    _ = ∑ i, (star (U : Matrix n n ℝ) * A * (U : Matrix n n ℝ)) i i *
        Real.log (hB.eigenvalues i) := by
      rw [trace_mul_diagonal]
end Matrix
