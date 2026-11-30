-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoSlotIndex_encode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:25.278141+00:00
-- url     : https://prove2.me/submissions/f9286b35-99c5-4df9-8133-b5c1ccfd78f2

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
theorem _root_.solution (k : Fin 6) (r : Fin 5) :
    caseTwoSlotIndex (k.1 * 5 + r.1) = (k, r) := by
  apply Prod.ext <;> apply Fin.ext <;> simp [caseTwoSlotIndex]
  · omega
end Auto.aux_caseTwo.ScratchCase2Witness
