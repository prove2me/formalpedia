-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_scaledBracketBump_nat_eq_real
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:50:36.911137+00:00
-- url     : https://prove2.me/submissions/19864b10-95d8-4cff-9f8b-9c86a1795cbd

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
theorem _root_.solution (N : ℕ) (s x : ℝ) :
    scaledBracketBump N s x = scaledBracketBumpReal (N : ℝ) s x := by
  unfold scaledBracketBump scaledBracketBumpReal
  change s⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ N =
    s⁻¹ * (1 + |s⁻¹ * x|) ^ (-(N : ℝ))
  rw [Real.rpow_neg (by positivity) (N : ℝ), Real.rpow_natCast]
  simp only [inv_pow]
end Auto.aux_caseTwo
