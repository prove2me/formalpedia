-- Prove2me | solution 1 for Matrix.traceMatrixRelativeEntropy_leftRight_integral_representation
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:54:13.187151+00:00
-- url     : https://prove2.me/submissions/a4e59e4b-74a4-4822-b55f-45fb758cf0e9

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
import Theorems.hex_04.hex_19.Thm_Matrix_integral_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap_density
import Theorems.hex_48.hex_f5.Thm_Matrix_traceMatrixRelativeEntropy_posDef_spectral_overlap
import Theorems.hex_71.hex_d3.Thm_Matrix_trace_sub_posDef_spectral_overlap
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
    traceMatrixRelativeEntropy A B =
      trace (A - B) +
        ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B := by
  let U := hA.isHermitian.eigenvectorUnitary
  let V := hB.isHermitian.eigenvectorUnitary
  let d := hA.isHermitian.eigenvalues
  let e := hB.isHermitian.eigenvalues
  let C : Matrix n n ℝ := star (U : Matrix n n ℝ) * (V : Matrix n n ℝ)
  have hD :
      traceMatrixRelativeEntropy A B =
        ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j)) := by
    simpa [U, V, d, e, C] using traceMatrixRelativeEntropy_posDef_spectral_overlap hA hB
  have htrace :
      trace (A - B) = ∑ i, ∑ j, (C i j) ^ 2 * (d i - e j) := by
    simpa [U, V, d, e, C] using trace_sub_posDef_spectral_overlap hA hB
  have hint :
      ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B =
        ∑ i, ∑ j,
          (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
    simpa [U, V, d, e, C] using
      integral_leftRightRelativeEntropyIntegrand_posDef_spectral_overlap_density hA hB
  calc
    traceMatrixRelativeEntropy A B =
        ∑ i, ∑ j, (C i j) ^ 2 * d i * (Real.log (d i) - Real.log (e j)) := hD
    _ = (∑ i, ∑ j, (C i j) ^ 2 * (d i - e j)) +
        ∑ i, ∑ j,
          (C i j) ^ 2 * (d i * (Real.log (d i) - Real.log (e j)) - (d i - e j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring
    _ = trace (A - B) +
        ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B := by
      rw [htrace, hint]
end Matrix
