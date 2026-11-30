-- Prove2me | solution 1 for Matrix.integral_posSemidef_of_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:49:18.407621+00:00
-- url     : https://prove2.me/submissions/13d74b4c-13e7-45e4-a348-fc42d20f8557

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
import Theorems.hex_b8.hex_02.Thm_Matrix_matrixQuadraticFormContinuousLinearMap_apply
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
variable {Ω : Type*} [MeasurableSpace Ω]
namespace Matrix
theorem _root_.solution
    {μ : Measure Ω} {M : Ω → Matrix n n ℝ}
    (hM_int : Integrable M μ) (hM_psd : ∀ᵐ ω ∂μ, (M ω).PosSemidef) :
    (∫ ω, M ω ∂μ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?hHerm ?hquad
  · refine Matrix.IsHermitian.ext fun i j => ?_
    have hentry : ∀ᵐ ω ∂μ,
        matrixEntryContinuousLinearMap j i (M ω) =
          matrixEntryContinuousLinearMap i j (M ω) := by
      filter_upwards [hM_psd] with ω hω
      exact hω.1.apply i j
    calc
      star ((∫ ω, M ω ∂μ) j i) =
          matrixEntryContinuousLinearMap j i (∫ ω, M ω ∂μ) := by simp
      _ = ∫ ω, matrixEntryContinuousLinearMap j i (M ω) ∂μ := by
        exact (ContinuousLinearMap.integral_comp_comm
          (matrixEntryContinuousLinearMap j i) hM_int).symm
      _ = ∫ ω, matrixEntryContinuousLinearMap i j (M ω) ∂μ := by
        exact integral_congr_ae hentry
      _ = matrixEntryContinuousLinearMap i j (∫ ω, M ω ∂μ) := by
        exact ContinuousLinearMap.integral_comp_comm
          (matrixEntryContinuousLinearMap i j) hM_int
      _ = (∫ ω, M ω ∂μ) i j := by simp
  · intro x
    have hq_int :
        Integrable
          (fun ω => dotProduct (star x) (Matrix.mulVec (M ω) x)) μ := by
      simpa [matrixQuadraticFormContinuousLinearMap_apply] using
        (matrixQuadraticFormContinuousLinearMap x).integrable_comp hM_int
    have hq_nonneg :
        0 ≤ᵐ[μ] fun ω => dotProduct (star x) (Matrix.mulVec (M ω) x) := by
      filter_upwards [hM_psd] with ω hω
      exact hω.dotProduct_mulVec_nonneg x
    calc
      0 ≤ ∫ ω, dotProduct (star x) (Matrix.mulVec (M ω) x) ∂μ :=
        integral_nonneg_of_ae hq_nonneg
      _ = matrixQuadraticFormContinuousLinearMap x (∫ ω, M ω ∂μ) := by
        calc
          ∫ ω, dotProduct (star x) (Matrix.mulVec (M ω) x) ∂μ =
              ∫ ω, matrixQuadraticFormContinuousLinearMap x (M ω) ∂μ := by
            exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
              (matrixQuadraticFormContinuousLinearMap_apply x (M ω)).symm)
          _ = matrixQuadraticFormContinuousLinearMap x (∫ ω, M ω ∂μ) := by
            exact ContinuousLinearMap.integral_comp_comm
              (matrixQuadraticFormContinuousLinearMap x) hM_int
      _ = dotProduct (star x) (Matrix.mulVec (∫ ω, M ω ∂μ) x) := by
        rw [matrixQuadraticFormContinuousLinearMap_apply]
end Matrix
