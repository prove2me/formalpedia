-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_simul_rescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:36.829135+00:00
-- url     : https://prove2.me/submissions/4edb1abd-0650-4b87-8503-57d4778bbcf5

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
theorem _root_.solution (N : ℕ) (c s x : ℝ) (hc : 0 < c) :
    c * scaledBracketBump N (c * s) (c * x) = scaledBracketBump N s x := by
  unfold scaledBracketBump
  have hcne : c ≠ 0 := ne_of_gt hc
  have harg : (c * s)⁻¹ * (c * x) = s⁻¹ * x := by
    field_simp [hcne]
  have hinv : c * (c * s)⁻¹ = s⁻¹ := by
    field_simp [hcne]
  rw [harg]
  calc
    c * ((c * s)⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ N) =
        (c * (c * s)⁻¹) * (1 + |s⁻¹ * x|)⁻¹ ^ N := by ring
    _ = s⁻¹ * (1 + |s⁻¹ * x|)⁻¹ ^ N := by rw [hinv]
end Auto.aux_caseThree
