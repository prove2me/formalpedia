-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_integrable_mul_of_continuous_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:07:51.575192+00:00
-- url     : https://prove2.me/submissions/b3cdae18-d597-4519-9591-5d2e80e0c956

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    {R K : ℝ → ℝ} {C : ℝ} (hR : Continuous R) (hC : 0 ≤ C)
    (hRbound : ∀ p : ℝ, |R p| ≤ C) (hK : Integrable K) :
    Integrable (fun p : ℝ => R p * K p) := by
  have _hC : 0 ≤ C := hC
  have hmajor : Integrable (fun p : ℝ => C * |K p|) := by
    simpa only [Real.norm_eq_abs] using hK.norm.const_mul C
  refine hmajor.mono' (hR.aestronglyMeasurable.mul hK.aestronglyMeasurable) ?_
  filter_upwards [] with p
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hRbound p) (abs_nonneg _)
end Auto.aux_caseTwo
