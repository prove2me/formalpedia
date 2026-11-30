-- Prove2me | solution 1 for RMT.ae_exp_mem_positiveDefiniteSymmetricMatrices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:01:13.820526+00:00
-- url     : https://prove2.me/submissions/53a5885d-fc59-473e-bdea-a981eef05b85

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_78.hex_f7.Thm_Matrix_exp_posDef_of_isHermitian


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
    {μ : Measure Ω} {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian) :
    ∀ᵐ ω ∂μ, exp (Z ω) ∈ Matrix.positiveDefiniteSymmetricMatrices n := by
  filter_upwards [hZ_symm] with ω hZω
  exact Matrix.exp_posDef_of_isHermitian hZω
end RMT
