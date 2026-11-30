-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Fourier.scratch_B2_simul_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:30.443046+00:00
-- url     : https://prove2.me/submissions/36b8ca3b-c1fe-48c0-9e14-b75c69e86350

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
theorem _root_.solution (c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBump 2 (c * s) (c * x) = scaledBracketBump 2 s x := by
  unfold scaledBracketBump
  have hcne : c ≠ 0 := ne_of_gt hc
  have harg : (c * s)⁻¹ * (c * x) = s⁻¹ * x := by
    field_simp [hcne]
  have hinv : c * (c * s)⁻¹ = s⁻¹ := by
    field_simp [hcne]
  rw [harg]
  calc
    c * ((c * s)⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ 2) =
        (c * (c * s)⁻¹) * (1 + |s⁻¹ * x|)⁻¹ ^ 2 := by ring
    _ = s⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ 2 := by rw [hinv]
end Auto.aux_caseTwo.ScratchCase2Fourier
