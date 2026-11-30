-- Prove2me | solution 1 for Matrix.posDef_spectral_conj_diag_entries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:33.572887+00:00
-- url     : https://prove2.me/submissions/502ceb99-8c43-49a7-b8c2-3d1ea5e256a0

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
import Theorems.hex_13.hex_d8.Thm_Matrix_conjTranspose_diagonal_mul_self_diag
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
    let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
    ∀ j,
      (star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ)) j j =
        ∑ i, d i * (C i j) ^ 2 := by
  intro U V d C j
  have hspecA : A = Unitary.conjStarAlgAut ℝ _ U (diagonal d) := by
    simpa [U, d] using hA.isHermitian.spectral_theorem
  have hC : C = star (U : Matrix n n ℝ) * (V : Matrix n n ℝ) := rfl
  have hconj :
      star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ) =
        star C * diagonal d * C := by
    rw [hspecA]
    simp [hC, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc,
      star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hconj]
  exact conjTranspose_diagonal_mul_self_diag C d j
end Matrix
