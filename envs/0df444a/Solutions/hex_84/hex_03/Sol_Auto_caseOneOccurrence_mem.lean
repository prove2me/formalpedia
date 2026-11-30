-- Prove2me | solution 1 for Auto.caseOneOccurrence_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:43:44.905133+00:00
-- url     : https://prove2.me/submissions/a91aa0e9-a020-4cd8-80d7-252e7e1eb1d1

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
namespace Auto
theorem _root_.solution (P : Multiset (SequencePair × Fin 2))
    (k : Fin P.card) : caseOneOccurrence P k ∈ P := by
  unfold caseOneOccurrence
  rw [← Multiset.mem_toList]
  exact List.get_mem _ _
end Auto
