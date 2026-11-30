-- Prove2me | solution 1 for TaylorBound.integrable_deriv_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:05:34.80024+00:00
-- url     : https://prove2.me/submissions/deefda26-846d-4377-8075-4573adcad2bd

import Definitions.hex_99.hex_42.Def_SLT_GaussianPoincare_EfronSteinApp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Theorems.hex_9c.hex_0c.Thm_EfronSteinApp_integrable_sq_of_bounded
import Theorems.hex_76.hex_4c.Thm_EfronSteinApp_measurable_rademacherSumProd


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function
open scoped ENNReal Topology
open TaylorBound
open EfronSteinApp RademacherApprox
variable (n : ℕ) [NeZero n]
namespace TaylorBound
theorem _root_.solution (n : ℕ) {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) :
    Integrable (fun x : RademacherSpace n => (deriv f (rademacherSumProd n x))^2)
      (rademacherProductMeasure n) := by
  have hcont := deriv_continuous_of_compactlySupported hf
  have hsupp := deriv_hasCompactSupport hf
  obtain ⟨C, hC⟩ := hsupp.exists_bound_of_continuous hcont
  apply integrable_sq_of_bounded (C := max 0 C)
  · exact hcont.aestronglyMeasurable.comp_aemeasurable
      (measurable_rademacherSumProd n).aemeasurable
  · exact le_max_left 0 C
  · filter_upwards with x
    exact (hC _).trans (le_max_right 0 C)
end TaylorBound
