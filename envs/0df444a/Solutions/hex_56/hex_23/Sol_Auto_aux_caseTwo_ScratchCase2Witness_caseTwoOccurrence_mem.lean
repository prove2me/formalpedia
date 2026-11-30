-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Witness.caseTwoOccurrence_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:09:39.948219+00:00
-- url     : https://prove2.me/submissions/48175d9c-3c31-4ce3-95ef-bd94967bba3b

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
theorem _root_.solution (P : Multiset (SequencePair × Fin 2))
    (k : Fin P.card) : caseTwoOccurrence P k ∈ P := by
  unfold caseTwoOccurrence
  rw [← Multiset.mem_toList]
  exact List.get_mem _ _
end Auto.aux_caseTwo.ScratchCase2Witness
