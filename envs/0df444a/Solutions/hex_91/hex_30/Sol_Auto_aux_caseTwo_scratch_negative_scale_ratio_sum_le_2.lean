-- Prove2me | solution 2 for Auto.aux_caseTwo.scratch_negative_scale_ratio_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:30.967283+00:00
-- url     : https://prove2.me/submissions/d3156760-958f-4cfe-ba36-a08f22a1f1b9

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
    (lambda t0 t1 : ℝ) (h : ℤ) (hlambda : 0 ≤ lambda)
    (ht0 : 0 < t0) (ht1 : 0 < t1)
    (h0 : lambda / t0 ≤ (2 : ℝ) ^ h)
    (h1 : lambda / t1 ≤ (2 : ℝ) ^ h) :
    lambda * (t0⁻¹ + t1⁻¹) ≤ (2 : ℝ) ^ (h + 1) := by
  have _hlambda : 0 ≤ lambda := hlambda
  have _ht0 : 0 < t0 := ht0
  have _ht1 : 0 < t1 := ht1
  have h0' : lambda * t0⁻¹ ≤ (2 : ℝ) ^ h := by
    rw [div_eq_mul_inv] at h0
    exact h0
  have h1' : lambda * t1⁻¹ ≤ (2 : ℝ) ^ h := by
    rw [div_eq_mul_inv] at h1
    exact h1
  calc
    lambda * (t0⁻¹ + t1⁻¹) = lambda * t0⁻¹ + lambda * t1⁻¹ := by ring
    _ ≤ (2 : ℝ) ^ h + (2 : ℝ) ^ h := add_le_add h0' h1'
    _ = (2 : ℝ) ^ (h + 1) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
      ring
end Auto.aux_caseTwo
