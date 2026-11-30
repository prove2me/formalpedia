-- Prove2me | solution 1 for Matrix.traceMatrixRelativeEntropy_eq_spectral_sums
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:52:17.244643+00:00
-- url     : https://prove2.me/submissions/c58d685b-63ef-4127-b1a5-87c6fcf1fb98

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
import Theorems.hex_f6.hex_36.Thm_Matrix_trace_mul_cfc_log_self_eq_sum_eigenvalues_log
import Theorems.hex_60.hex_e7.Thm_Matrix_trace_mul_cfc_log_eq_sum_diag_conj_spectral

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
    (A B : Matrix n n ℝ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    traceMatrixRelativeEntropy A B =
      (∑ i, hA.eigenvalues i * Real.log (hA.eigenvalues i)) -
        ∑ i, (star (hB.eigenvectorUnitary : Matrix n n ℝ) * A *
            (hB.eigenvectorUnitary : Matrix n n ℝ)) i i *
          Real.log (hB.eigenvalues i) := by
  unfold traceMatrixRelativeEntropy
  rw [mul_sub, trace_sub]
  rw [trace_mul_cfc_log_self_eq_sum_eigenvalues_log hA]
  rw [trace_mul_cfc_log_eq_sum_diag_conj_spectral A B hB]
end Matrix
