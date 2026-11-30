-- Prove2me | solution 1 for RMT.lieb_inequality_random_matrices_hdp_of_deterministic_lieb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:02:31.645452+00:00
-- url     : https://prove2.me/submissions/0d23655b-1a34-46d1-b6b1-7c9fe687cfd2

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Theorems.hex_65.hex_7f.Thm_RMT_lieb_inequality_random_matrices_hdp_of_liebTraceFunction_integral_le
import Theorems.hex_fd.hex_f8.Thm_RMT_liebTraceFunction_integral_le_of_deterministic_lieb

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
    (H : Matrix n n ℝ) (Z : Ω → Matrix n n ℝ) :
    lieb_inequality_random_matrices_hdp μ H Z := by
  intro hH hZ_symm h_trace_integrable h_exp_integrable
  exact lieb_inequality_random_matrices_hdp_of_liebTraceFunction_integral_le μ H Z hZ_symm
    (liebTraceFunction_integral_le_of_deterministic_lieb μ H Z hH hZ_symm
      h_trace_integrable h_exp_integrable)
end RMT
