-- Prove2me | solution 1 for QEC.Semantics.FiniteInstrument.bind_nestedTensor_coordinateOperator_branchOperator_filter_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T14:36:35.927192+00:00
-- url     : https://prove2.me/submissions/d94164ab-90c4-436c-9ad4-2a9c5e927714

import Definitions.hex_1a.hex_62.Def_QEC_Semantics_Instruments_Branches_BranchOperatorLinear
import Definitions.hex_ab.hex_2b.Def_QEC_Semantics_Instruments_NestedTensor_FilteredMarginalBranchOperator
import Definitions.hex_6d.hex_81.Def_QEC_Semantics_Instruments_Sequential_FilteredBranchOperator
import Definitions.hex_a3.hex_64.Def_QEC_Semantics_Instruments_Sequential_NestedFilteredMarginalBranchOperator
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_d9.hex_45.Thm_QEC_Semantics_FiniteInstrument_bind_branchOperator_filter_sum_eq
import Theorems.hex_a5.hex_59.Thm_QEC_Semantics_FiniteInstrument_branchOperator_sum
import Theorems.hex_bc.hex_59.Thm_QEC_Semantics_FiniteInstrument_branchOperator_zero
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_32.hex_2f.Thm_QEC_Semantics_FiniteInstrument_fixedDensityReplacementSwap_apply_tmul
import Theorems.hex_4b.hex_6e.Thm_QEC_Semantics_FiniteInstrument_leftMarginal_tensorDensity
import Theorems.hex_0d.hex_a6.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerAcceptedIndices
import Theorems.hex_14.hex_c8.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerObservedAcceptedIndices
import Theorems.hex_5e.hex_a5.Thm_QEC_Semantics_FiniteInstrument_nestedTensor_coordinateOperator_branchOperator_filter_sum_eq
import Theorems.hex_b0.hex_2e.Thm_QEC_Semantics_FiniteInstrument_partialTraceRightRaw_mapDensity_tensorDensity
import Theorems.hex_96.hex_99.Thm_QEC_Semantics_FiniteInstrument_rawBranchOperator_apply
import Theorems.hex_72.hex_3e.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_succ_apply
import Theorems.hex_af.hex_96.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_zero_apply
import Theorems.hex_55.hex_52.Thm_QEC_Semantics_FiniteInstrument_tensorPowerInputMarginal_productInput
import Theorems.hex_1a.hex_d4.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_apply
import Theorems.hex_e6.hex_69.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_symm_at
import Theorems.hex_16.hex_91.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_apply_basis
import Theorems.hex_f7.hex_9d.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_symm_apply_basis
import Theorems.hex_7f.hex_d5.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedPartialTraceChannel_apply
import Theorems.hex_ba.hex_68.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedRegisterReindex_apply_basis
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.branchOperator_zero
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.fixedDensityReplacementSwap_apply_tmul
attribute [local simp] QEC.Semantics.FiniteInstrument.leftMarginal_tensorDensity
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerObservedAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.partialTraceRightRaw_mapDensity_tensorDensity
attribute [local simp] QEC.Semantics.FiniteInstrument.rawBranchOperator_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_succ_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_zero_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerInputMarginal_productInput
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_symm_at
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_symm_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedPartialTraceChannel_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedRegisterReindex_apply_basis
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.log2Matrix_apply
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.logMatrix_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
universe u v w x y
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators
noncomputable section
open QEC.Semantics.FiniteInstrument
variable {kappa : Type v} [Fintype kappa]
variable {Omega : Type w} [Fintype Omega]
variable {kappaTwo : Type x} [Fintype kappaTwo]
variable {Xi : Type y} [Fintype Xi]
variable {H K L : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K] [FiniteQuantumSystem K]
variable [NormedAddCommGroup L] [InnerProductSpace Complex L] [FiniteQuantumSystem L]
namespace QEC.Semantics.FiniteInstrument
theorem _root_.solution
    (branches depth : Nat)
    (I : FiniteInstrument kappa Omega H
      (nestedTensorCarrier K branches depth))
    (J : FiniteInstrument kappaTwo Xi K L) (hJ : J.kraus.Complete)
    (firstPredicate : Omega -> Prop) [DecidablePred firstPredicate]
    (secondPredicate : Xi -> Prop) [DecidablePred secondPredicate]
    (path : nestedTensorPath branches depth)
    (A : Operator H) :
    nestedTensorCoordinateOperator L branches depth path
        (∑ outcome : Sigma fun _ : Omega => nestedTensorHistory Xi branches depth,
          if firstPredicate outcome.1 ∧
              secondPredicate
                (nestedTensorHistoryAt Xi branches depth outcome.2 path) then
            (I.bind (fun _ => nestedTensorPower J branches depth)).branchOperator
              outcome A
          else 0) =
      ∑ localOutcome : Xi,
        if secondPredicate localOutcome then
          J.branchOperator localOutcome
            (nestedTensorCoordinateOperator K branches depth path
              (∑ firstOutcome : Omega,
                if firstPredicate firstOutcome then
                  I.branchOperator firstOutcome A
                else 0))
        else 0 := by
  rw [bind_branchOperator_filter_sum_eq
    I (fun _ => nestedTensorPower J branches depth)
    firstPredicate
    (fun _ history => secondPredicate
      (nestedTensorHistoryAt Xi branches depth history path)) A]
  calc
    nestedTensorCoordinateOperator L branches depth path
        (∑ firstOutcome : Omega,
          if firstPredicate firstOutcome then
            ∑ history : nestedTensorHistory Xi branches depth,
              if secondPredicate
                  (nestedTensorHistoryAt Xi branches depth history path) then
                (nestedTensorPower J branches depth).branchOperator history
                  (I.branchOperator firstOutcome A)
              else 0
          else 0) =
      ∑ firstOutcome : Omega,
        if firstPredicate firstOutcome then
          ∑ localOutcome : Xi,
            if secondPredicate localOutcome then
              J.branchOperator localOutcome
                (nestedTensorCoordinateOperator K branches depth path
                  (I.branchOperator firstOutcome A))
            else 0
        else 0 := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro firstOutcome _
      by_cases hfirst : firstPredicate firstOutcome
      · rw [if_pos hfirst, if_pos hfirst]
        exact nestedTensor_coordinateOperator_branchOperator_filter_sum_eq
          J hJ secondPredicate branches depth
          (I.branchOperator firstOutcome A) path
      · simp [hfirst]
    _ = ∑ localOutcome : Xi,
        if secondPredicate localOutcome then
          J.branchOperator localOutcome
            (nestedTensorCoordinateOperator K branches depth path
              (∑ firstOutcome : Omega,
                if firstPredicate firstOutcome then
                  I.branchOperator firstOutcome A
                else 0))
        else 0 := by
      calc
        _ = ∑ firstOutcome : Omega,
            ∑ localOutcome : Xi,
              if firstPredicate firstOutcome ∧
                  secondPredicate localOutcome then
                J.branchOperator localOutcome
                  (nestedTensorCoordinateOperator K branches depth path
                    (I.branchOperator firstOutcome A))
              else 0 := by
            apply Finset.sum_congr rfl
            intro firstOutcome _
            by_cases hfirst : firstPredicate firstOutcome
            · simp [hfirst]
            · simp [hfirst]
        _ = ∑ localOutcome : Xi,
            ∑ firstOutcome : Omega,
              if firstPredicate firstOutcome ∧
                  secondPredicate localOutcome then
                J.branchOperator localOutcome
                  (nestedTensorCoordinateOperator K branches depth path
                    (I.branchOperator firstOutcome A))
              else 0 := by
            rw [Finset.sum_comm]
        _ = _ := by
            apply Finset.sum_congr rfl
            intro localOutcome _
            by_cases hlocal : secondPredicate localOutcome
            · simp only [hlocal, and_true]
              rw [map_sum, branchOperator_sum]
              apply Finset.sum_congr rfl
              intro firstOutcome _
              by_cases hfirst : firstPredicate firstOutcome
              · simp [hfirst]
              · simp [hfirst]
            · simp [hlocal]
end QEC.Semantics.FiniteInstrument
