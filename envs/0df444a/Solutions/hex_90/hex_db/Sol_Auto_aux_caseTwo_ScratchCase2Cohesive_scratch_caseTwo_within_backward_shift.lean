-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_within_backward_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:28:00.4712+00:00
-- url     : https://prove2.me/submissions/5f5e6539-0864-40df-8881-c1c0803f5eb3

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_93.hex_be.Thm_Auto_aux_spacedSequence_monotone


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution (a : ℤ → ℝ) (ha : SpacedSequence a)
    (d : ℕ) :
    WithinSequenceDistance a (fun j => a (j - (d : ℤ) - 1)) (d + 1) := by
  intro j
  constructor
  · apply le_of_eq
    congr 1
    push_cast
    ring
  · apply aux_spacedSequence_monotone ha
    push_cast
    omega
end Auto.aux_caseTwo.ScratchCase2Cohesive
