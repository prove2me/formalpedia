-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_caseTwo_translate_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:43:11.455477+00:00
-- url     : https://prove2.me/submissions/6fdd82c9-6e70-44e7-a93c-5ca80d8265ab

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
    (B : RealPlane → ℝ) (v : RealPlane)
    (hcentered : Integrable (fun p : ℝ =>
      B (-(v.2 - v.1) / 2 - p, (v.2 - v.1) / 2 - p))) :
    Integrable (fun p : ℝ => B (v.1 - p, v.2 - p)) := by
  let w₀ : ℝ := (v.1 + v.2) / 2
  let w₁ : ℝ := (v.2 - v.1) / 2
  have htranslate := hcentered.comp_sub_right w₀
  have heq : (fun p : ℝ =>
      B (-(v.2 - v.1) / 2 - (p - w₀), (v.2 - v.1) / 2 - (p - w₀))) =
      (fun p : ℝ => B (v.1 - p, v.2 - p)) := by
    funext p
    dsimp [w₀]
    congr 1; ring_nf
  rw [heq] at htranslate
  exact htranslate
end Auto.aux_caseTwo
