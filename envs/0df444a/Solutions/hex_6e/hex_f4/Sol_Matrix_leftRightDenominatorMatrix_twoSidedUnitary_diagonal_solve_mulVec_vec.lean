-- Prove2me | solution 1 for Matrix.leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:50:23.61889+00:00
-- url     : https://prove2.me/submissions/c4cb5550-04c7-4dae-96cb-2125afc1f72f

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
import Theorems.hex_76.hex_50.Thm_Matrix_leftRightDenominatorMatrix_twoSidedUnitary_mulVec_vec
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
    (U V : unitaryGroup n ℝ) {d e : n → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    {t : ℝ} (ht : 0 ≤ t) (Y : Matrix n n ℝ) :
    let W : Matrix n n ℝ := fun i j => Y i j / (d i + t * e j)
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U (diagonal d))
        (Unitary.conjStarAlgAut ℝ _ V (diagonal e)) t *ᵥ
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
        vec ((U : Matrix n n ℝ) * Y * star (V : Matrix n n ℝ)) := by
  intro W
  rw [leftRightDenominatorMatrix_twoSidedUnitary_mulVec_vec]
  apply congr_arg Matrix.vec
  congr 2
  ext i j
  have hden : d i + t * e j ≠ 0 := by
    exact ne_of_gt (add_pos_of_pos_of_nonneg (hd i) (mul_nonneg ht (le_of_lt (he j))))
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_mul, Matrix.mul_diagonal]
  dsimp only [W]
  simp only [div_eq_mul_inv]
  calc
    d i * (Y i j * (d i + t * e j)⁻¹) +
        t * (Y i j * (d i + t * e j)⁻¹ * e j) =
      (d i + t * e j) * (Y i j * (d i + t * e j)⁻¹) := by
        ring
    _ = Y i j := by
      field_simp [hden]
end Matrix
