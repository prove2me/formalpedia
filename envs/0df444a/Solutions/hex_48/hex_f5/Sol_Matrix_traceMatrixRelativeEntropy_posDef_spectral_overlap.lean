-- Prove2me | solution 1 for Matrix.traceMatrixRelativeEntropy_posDef_spectral_overlap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:56.156716+00:00
-- url     : https://prove2.me/submissions/6287e0d8-6269-4cb8-b319-1aff574432ee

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
import Theorems.hex_55.hex_06.Thm_Matrix_posDef_spectral_conj_diag_entries
import Theorems.hex_ac.hex_3b.Thm_Matrix_traceMatrixRelativeEntropy_eq_spectral_sums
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
    traceMatrixRelativeEntropy A B =
      ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j)) := by
  intro U V d e C
  let CU : unitaryGroup n ℝ := star U * V
  have hCU : (CU : Matrix n n ℝ) = C := by
    simp [CU, C, U, V]
  have hrow : ∀ i, ∑ j, (C i j) ^ 2 = 1 := by
    intro i
    simpa [hCU] using unitaryGroup_sum_sq_row CU i
  have hdiag :
      ∀ j, (star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ)) j j =
        ∑ i, d i * (C i j) ^ 2 := by
    simpa [U, V, d, C] using posDef_spectral_conj_diag_entries hA hB
  rw [traceMatrixRelativeEntropy_eq_spectral_sums A B hA.isHermitian hB.isHermitian]
  change
    (∑ i, d i * Real.log (d i)) -
      ∑ j, (star (V : Matrix n n ℝ) * A * (V : Matrix n n ℝ)) j j *
        Real.log (e j) =
      ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j))
  simp_rw [hdiag]
  have hfirst :
      ∑ i, d i * Real.log (d i) =
        ∑ i, ∑ j, (C i j) ^ 2 * (d i * Real.log (d i)) := by
    calc
      ∑ i, d i * Real.log (d i) =
          ∑ i, (∑ j, (C i j) ^ 2) * (d i * Real.log (d i)) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [hrow i, one_mul]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * (d i * Real.log (d i)) := by
        simp [Finset.sum_mul]
  have hsecond :
      ∑ j, (∑ i, d i * (C i j) ^ 2) * Real.log (e j) =
        ∑ i, ∑ j, (C i j) ^ 2 * d i * Real.log (e j) := by
    calc
      ∑ j, (∑ i, d i * (C i j) ^ 2) * Real.log (e j) =
          ∑ j, ∑ i, d i * (C i j) ^ 2 * Real.log (e j) := by
        simp [Finset.sum_mul]
      _ = ∑ i, ∑ j, d i * (C i j) ^ 2 * Real.log (e j) := by
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, (C i j) ^ 2 * d i * Real.log (e j) := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        refine Finset.sum_congr rfl ?_
        intro j hj
        ring
  rw [hfirst, hsecond]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  ring
end Matrix
