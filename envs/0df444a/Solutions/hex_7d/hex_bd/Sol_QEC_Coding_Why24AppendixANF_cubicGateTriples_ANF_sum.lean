-- Prove2me | solution 1 for QEC.Coding.Why24AppendixANF.cubicGateTriples_ANF_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T05:40:48.171409+00:00
-- url     : https://prove2.me/submissions/425e9ef8-35f9-4fc5-b856-33c4aa59b5a1

import Definitions.hex_db.hex_85.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_ListStructure
import Definitions.hex_fe.hex_c0.Def_QEC_Coding_QuditQubitConversion_AppendixANF_Gate_Certificate
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_70.hex_4b.Thm_QEC_Coding_Why24AppendixANF_cubicGateCoefficient_eq_indicator
import Theorems.hex_2b.hex_96.Thm_QEC_Coding_Why24AppendixANF_cubicGateTriples_nodup
import Theorems.hex_67.hex_3e.Thm_QEC_Coding_Why24AppendixANF_cubicGateTriples_ordered
import Theorems.hex_7e.hex_c7.Thm_QEC_Coding_Why24BooleanANF_evaluate_generator
import Theorems.hex_c2.hex_38.Thm_QEC_Coding_Why24BooleanANF_generator_mul_self
import Theorems.hex_cf.hex_59.Thm_QEC_Coding_why24QuditZ_apply
import Theorems.hex_b1.hex_35.Thm_QEC_Coding_why24U_apply
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.Why24BooleanANF.evaluate_generator
attribute [local simp] QEC.Coding.Why24BooleanANF.generator_mul_self
attribute [local simp] QEC.Coding.why24QuditZ_apply
attribute [local simp] QEC.Coding.why24U_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
noncomputable section
namespace QEC.Coding.Why24AppendixANF
open scoped BigOperators
open Why24BooleanANF
private theorem listSum_eq_fintypeIndicator
    {Entry Value : Type*} [Fintype Entry] [BEq Entry] [LawfulBEq Entry]
    [DecidableEq Entry]
    [AddCommMonoid Value] (entries : List Entry) (hentries : entries.Nodup)
    (value : Entry → Value) :
    (entries.map value).sum =
      ∑ entry : Entry, if entry ∈ entries then value entry else 0 := by
  classical
  calc
    (entries.map value).sum = ∑ entry ∈ entries.toFinset, value entry :=
      (List.sum_toFinset value hentries).symm
    _ = ∑ entry ∈ entries.toFinset,
        if entry ∈ entries then value entry else 0 := by
          apply Finset.sum_congr rfl
          intro entry hentry
          simp only [List.mem_toFinset.mp hentry, if_pos]
    _ = ∑ entry ∈ (Finset.univ : Finset Entry),
        if entry ∈ entries then value entry else 0 := by
          apply Finset.sum_subset (Finset.subset_univ entries.toFinset)
          intro entry _ hentry
          have hnot : entry ∉ entries := fun hmem =>
            hentry (List.mem_toFinset.mpr hmem)
          rw [if_neg hnot]
    _ = ∑ entry : Entry, if entry ∈ entries then value entry else 0 := rfl
private theorem listSum_eq_orderedCoefficient
    {Entry Value : Type*} [Fintype Entry] [BEq Entry] [LawfulBEq Entry]
    [DecidableEq Entry]
    [AddCommMonoid Value] [Module (ZMod 2) Value]
    (entries : List Entry) (hentries : entries.Nodup)
    (ordered : Entry → Prop) [DecidablePred ordered]
    (hordered : ∀ entry ∈ entries, ordered entry)
    (coefficient : Entry → ZMod 2)
    (hcoefficient : ∀ entry, coefficient entry =
      if entry ∈ entries then 1 else 0)
    (value : Entry → Value) :
    (entries.map value).sum =
      ∑ entry : Entry, if ordered entry then
        coefficient entry • value entry
      else 0 := by
  rw [listSum_eq_fintypeIndicator entries hentries]
  apply Finset.sum_congr rfl
  intro entry _
  by_cases hmem : entry ∈ entries
  · have hord := hordered entry hmem
    simp [hmem, hord, hcoefficient entry]
  · simp [hmem, hcoefficient entry]
end QEC.Coding.Why24AppendixANF
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.Why24AppendixANF
open scoped BigOperators
open Why24BooleanANF
namespace QEC.Coding.Why24AppendixANF
theorem _root_.solution :
    (cubicGateTriples.map
      (fun triple => generator triple.1 * generator triple.2.1 *
        generator triple.2.2)).sum =
      ∑ triple : Fin 10 × Fin 10 × Fin 10,
        if triple.1 < triple.2.1 ∧ triple.2.1 < triple.2.2 then
          cubicGateCoefficient triple.1 triple.2.1 triple.2.2 •
            (generator triple.1 * generator triple.2.1 *
              generator triple.2.2)
        else 0 := by
  exact listSum_eq_orderedCoefficient cubicGateTriples
    cubicGateTriples_nodup
    (fun triple => triple.1 < triple.2.1 ∧ triple.2.1 < triple.2.2)
    cubicGateTriples_ordered
    (fun triple => cubicGateCoefficient triple.1 triple.2.1 triple.2.2)
    cubicGateCoefficient_eq_indicator
    (fun triple => generator triple.1 * generator triple.2.1 *
      generator triple.2.2)
end QEC.Coding.Why24AppendixANF
