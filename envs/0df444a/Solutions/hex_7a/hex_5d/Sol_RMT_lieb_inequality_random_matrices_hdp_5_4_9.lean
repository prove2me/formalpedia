-- Prove2me | solution 1 for RMT.lieb_inequality_random_matrices_hdp_5_4_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:03:07.274377+00:00
-- url     : https://prove2.me/submissions/af7946fa-0851-4279-8363-947d3c90a37f

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_6d.hex_b4.Thm_RMT_lieb_inequality_random_matrices_hdp_of_deterministic_lieb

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
    (hH : H.IsHermitian)
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (h_trace_integrable : Integrable (fun ω => Matrix.trace (exp (H + Z ω))) μ)
    (h_exp_integrable : Integrable (fun ω => exp (Z ω)) μ) :
    ∫ ω, Matrix.trace (exp (H + Z ω)) ∂μ ≤
      Matrix.trace (exp (H + CFC.log (∫ ω, exp (Z ω) ∂μ))) :=
  lieb_inequality_random_matrices_hdp_of_deterministic_lieb μ H Z
    hH hZ_symm h_trace_integrable h_exp_integrable
end RMT
