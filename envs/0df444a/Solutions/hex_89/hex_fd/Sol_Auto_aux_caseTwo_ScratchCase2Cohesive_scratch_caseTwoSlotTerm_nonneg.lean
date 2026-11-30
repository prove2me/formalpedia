-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoSlotTerm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:59:03.204399+00:00
-- url     : https://prove2.me/submissions/6ea44af7-c63b-44f9-8f9a-8479164b9fe5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_7a.hex_84.Thm_Auto_aux_kernelBracketProduct_nonneg
public import Theorems.hex_9f.hex_60.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoExactSlotOf_spaced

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
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (v : RealPlane) (r : Fin 5) :
    0 ≤ scratch_caseTwoSlotTerm lam q j v r := by
  have hs := ScratchCase2Witness.caseTwoExactSlotOf_spaced lam hlam q hq r
  unfold scratch_caseTwoSlotTerm
  exact aux_kernelBracketProduct_nonneg _ hs j v
end Auto.aux_caseTwo.ScratchCase2Cohesive
