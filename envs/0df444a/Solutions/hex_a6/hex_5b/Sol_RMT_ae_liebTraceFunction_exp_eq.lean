-- Prove2me | solution 1 for RMT.ae_liebTraceFunction_exp_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:51:47.709163+00:00
-- url     : https://prove2.me/submissions/addb5cac-82ad-47a8-8b69-fc5891dc5e91

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_17.hex_7b.Thm_Matrix_liebTraceFunction_exp_eq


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
    {μ : Measure Ω} (H : Matrix n n ℝ) {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    ∀ᵐ ω ∂μ,
      Matrix.liebTraceFunction H (exp (Z ω)) = Matrix.trace (exp (H + Z ω)) := by
  filter_upwards [hZ_symm] with ω hZω
  exact Matrix.liebTraceFunction_exp_eq H hZω
end RMT
