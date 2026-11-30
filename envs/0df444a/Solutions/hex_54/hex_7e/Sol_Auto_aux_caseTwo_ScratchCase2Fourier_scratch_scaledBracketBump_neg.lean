-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_scaledBracketBump_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:51:04.390921+00:00
-- url     : https://prove2.me/submissions/16942bb5-609e-49d5-a5a0-2e319369cec4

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
open Auto.aux_caseTwo.ScratchCase2Fourier
namespace Auto.aux_caseTwo.ScratchCase2Fourier
theorem _root_.solution (N : ℕ) (s x : ℝ) :
    scaledBracketBump N s (-x) = scaledBracketBump N s x := by
  unfold scaledBracketBump
  rw [mul_neg, abs_neg]
end Auto.aux_caseTwo.ScratchCase2Fourier
