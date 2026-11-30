-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoB_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:05.692397+00:00
-- url     : https://prove2.me/submissions/e42ae321-e0b2-4a2b-9a86-427eb8c7a35b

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
theorem _root_.solution : caseTwoB.card ≤ C_gaussianDominationCombinedCard := by
  norm_num [caseTwoB, C_gaussianDominationCombinedCard]
end Auto.aux_caseTwo.ScratchCase2Witness
