-- Prove2me | solution 1 for RMT.lieb_inequality_random_matrices_hdp_of_liebTraceFunction_integral_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:25.24348+00:00
-- url     : https://prove2.me/submissions/5799614e-5a77-4bf0-a8e9-0da27244c076

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_a6.hex_5b.Thm_RMT_ae_liebTraceFunction_exp_eq

set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]
namespace RMT
theorem _root_.solution
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_lieb_jensen :
      ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ ≤
        Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ)) :
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
      Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) := by
  calc
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ =
        ∫ ω, Matrix.liebTraceFunction H (exp (Z ω)) ∂μ := by
          exact integral_congr_ae ((ae_liebTraceFunction_exp_eq H hZ_symm).mono
            fun _ hω => hω.symm)
    _ ≤ Matrix.liebTraceFunction H (∫ ω, exp (Z ω) ∂μ) := h_lieb_jensen
    _ = Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) := rfl
end RMT
