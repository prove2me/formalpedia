-- Prove2me | solution 1 for Matrix.leftRightDenominatorMatrix_twoSidedUnitary_mulVec_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:45.891734+00:00
-- url     : https://prove2.me/submissions/ef91a4f7-49da-43b5-9526-dc84fc90df45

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
import Theorems.hex_09.hex_ec.Thm_Matrix_leftRightDenominatorMatrix_mulVec_vec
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
    (U V : unitaryGroup n ℝ) (A B X : Matrix n n ℝ) (t : ℝ) :
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U A) (Unitary.conjStarAlgAut ℝ _ V B) t *ᵥ
      vec ((U : Matrix n n ℝ) * X * star (V : Matrix n n ℝ)) =
        vec ((U : Matrix n n ℝ) * (A * X + t • (X * B)) * star (V : Matrix n n ℝ)) := by
  rw [leftRightDenominatorMatrix_mulVec_vec]
  apply congr_arg Matrix.vec
  calc
    Unitary.conjStarAlgAut ℝ _ U A *
          ((U : Matrix n n ℝ) * X * star (V : Matrix n n ℝ)) +
        t • (((U : Matrix n n ℝ) * X * star (V : Matrix n n ℝ)) *
          Unitary.conjStarAlgAut ℝ _ V B)
        = (U : Matrix n n ℝ) * (A * X) * star (V : Matrix n n ℝ) +
          t • ((U : Matrix n n ℝ) * (X * B) * star (V : Matrix n n ℝ)) := by
      have hcancelU : ∀ Y : Matrix n n ℝ,
          star (U : Matrix n n ℝ) * ((U : Matrix n n ℝ) * Y) = Y := by
        intro Y
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      have hcancelV : ∀ Y : Matrix n n ℝ,
          star (V : Matrix n n ℝ) * ((V : Matrix n n ℝ) * Y) = Y := by
        intro Y
        rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, Matrix.one_mul]
      simp [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, hcancelU, hcancelV]
    _ = (U : Matrix n n ℝ) * (A * X + t • (X * B)) * star (V : Matrix n n ℝ) := by
      rw [Matrix.mul_add, Matrix.add_mul]
      simp [Matrix.mul_assoc]
end Matrix
