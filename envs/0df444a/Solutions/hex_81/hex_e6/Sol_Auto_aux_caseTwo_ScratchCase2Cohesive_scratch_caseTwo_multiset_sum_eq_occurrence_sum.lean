-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_multiset_sum_eq_occurrence_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:30:31.541159+00:00
-- url     : https://prove2.me/submissions/6dc99a0e-1d54-4e55-85a7-5ce1283ce6f5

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution
    {R : Type*} [AddCommMonoid R] (P : Multiset (SequencePair × Fin 2))
    (F : SequencePair × Fin 2 → R) :
    (P.map F).sum = ∑ k : Fin P.card, F (ScratchCase2Witness.caseTwoOccurrence P k) := by
  rw [← Multiset.sum_map_toList, ← Fin.sum_univ_fun_getElem]
  let e : Fin P.card ≃ Fin P.toList.length :=
    finCongr (Multiset.length_toList P).symm
  symm
  refine Fintype.sum_equiv e
    (fun k => F (ScratchCase2Witness.caseTwoOccurrence P k))
    (fun l => F (P.toList.get l)) ?_
  intro k
  simp [e, ScratchCase2Witness.caseTwoOccurrence]
end Auto.aux_caseTwo.ScratchCase2Cohesive
