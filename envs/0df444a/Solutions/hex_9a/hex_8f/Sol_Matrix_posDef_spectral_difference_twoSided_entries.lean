-- Prove2me | solution 1 for Matrix.posDef_spectral_difference_twoSided_entries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:27.537042+00:00
-- url     : https://prove2.me/submissions/661ef993-9915-4aeb-bb02-8309dddd28df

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
    ∀ i j,
      (star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j =
        (d i - e j) * C i j := by
  intro U V d e C i j
  have hspecA : A = Unitary.conjStarAlgAut ℝ _ U (diagonal d) := by
    simpa [U, d] using hA.isHermitian.spectral_theorem
  have hspecB : B = Unitary.conjStarAlgAut ℝ _ V (diagonal e) := by
    simpa [V, e] using hB.isHermitian.spectral_theorem
  have hC : C = star (U : Matrix n n ℝ) * (V : Matrix n n ℝ) := rfl
  have hcancelU : ∀ Y : Matrix n n ℝ,
      star (U : Matrix n n ℝ) * ((U : Matrix n n ℝ) * Y) = Y := by
    intro Y
    rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
  have hleft :
      star (U : Matrix n n ℝ) * A * (V : Matrix n n ℝ) = diagonal d * C := by
    rw [hspecA]
    simp [hC, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hcancelU]
  have hright :
      star (U : Matrix n n ℝ) * B * (V : Matrix n n ℝ) = C * diagonal e := by
    rw [hspecB]
    simp [hC, Unitary.conjStarAlgAut_apply, Matrix.mul_assoc]
  calc
    (star (U : Matrix n n ℝ) * (A - B) * (V : Matrix n n ℝ)) i j =
        (star (U : Matrix n n ℝ) * A * (V : Matrix n n ℝ) -
          star (U : Matrix n n ℝ) * B * (V : Matrix n n ℝ)) i j := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = (diagonal d * C - C * diagonal e) i j := by
      rw [hleft, hright]
    _ = (d i - e j) * C i j := by
      simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
      ring
end Matrix
