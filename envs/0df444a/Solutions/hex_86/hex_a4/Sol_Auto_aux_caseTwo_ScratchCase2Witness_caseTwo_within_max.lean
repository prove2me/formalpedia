-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwo_within_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:16.906257+00:00
-- url     : https://prove2.me/submissions/3b482507-e28f-4322-9cc9-8358ba113b31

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
open Auto.aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Witness
theorem _root_.solution {a q₀ q₁ : ℤ → ℝ} {d : ℕ}
    (hq₀ : WithinSequenceDistance a q₀ d) (hq₁ : WithinSequenceDistance a q₁ d) :
    WithinSequenceDistance a (fun j => max (q₀ j) (q₁ j)) d := by
  intro j
  constructor
  · exact (hq₀ j).1.trans (le_max_left _ _)
  · exact max_le (hq₀ j).2 (hq₁ j).2
end Auto.aux_caseTwo.ScratchCase2Witness
