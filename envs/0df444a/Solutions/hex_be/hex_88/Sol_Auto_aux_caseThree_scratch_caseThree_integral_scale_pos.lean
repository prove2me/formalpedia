-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_integral_scale_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:47.722456+00:00
-- url     : https://prove2.me/submissions/0f7b6d25-6dfd-45ab-9479-b48736fcebdd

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
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution (c : ℝ) (hc : 0 < c)
    (g : ℝ → ℝ) :
    (∫ p : ℝ, c * g (c * p)) = ∫ x : ℝ, g x := by
  rw [integral_const_mul, Measure.integral_comp_mul_left]
  simp only [smul_eq_mul, abs_of_pos (inv_pos.mpr hc)]
  field_simp [hc.ne']
end Auto.aux_caseThree
