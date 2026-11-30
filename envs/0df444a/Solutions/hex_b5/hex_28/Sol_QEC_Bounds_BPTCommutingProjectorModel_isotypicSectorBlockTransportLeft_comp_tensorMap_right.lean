-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.isotypicSectorBlockTransportLeft_comp_tensorMap_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T15:03:46.686621+00:00
-- url     : https://prove2.me/submissions/87296f48-1503-4574-8e0e-da4d7cfc46e7

import Definitions.hex_85.hex_ce.Def_QEC_Bounds_BPTDisentangling_Sectors_Transport
import Definitions.hex_3f.hex_36.Def_QEC_Bounds_BPTDisentangling_Joint_BlockTransport
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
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
import Theorems.hex_52.hex_5a.Thm_QEC_Semantics_QuditSubsystem_ScalarCompression_add
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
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
attribute [local simp] QEC.Semantics.QuditSubsystem.registerFactorizationWithReference_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open scoped BigOperators ComplexOrder TensorProduct
universe u v
open QEC.Bounds.BPTCommutingProjectorModel
variable {L : BPTQuditLattice} {kappa : Type v} [Fintype kappa]
namespace QEC.Bounds.BPTCommutingProjectorModel
theorem _root_.solution
    {A H W N C C' : Type u}
    [NormedAddCommGroup A] [InnerProductSpace Complex A] [Semantics.FiniteQuantumSystem A]
    [NormedAddCommGroup H] [InnerProductSpace Complex H] [Semantics.FiniteQuantumSystem H]
    [NormedAddCommGroup W] [InnerProductSpace Complex W] [Semantics.FiniteQuantumSystem W]
    [NormedAddCommGroup N] [InnerProductSpace Complex N] [Semantics.FiniteQuantumSystem N]
    [NormedAddCommGroup C] [InnerProductSpace Complex C] [Semantics.FiniteQuantumSystem C]
    [NormedAddCommGroup C'] [InnerProductSpace Complex C'] [Semantics.FiniteQuantumSystem C']
    (U : Semantics.UnitaryTransport H (Semantics.CompositeSystem W N))
    (K : C →ₗ[Complex] C') :
    (isotypicSectorBlockTransportLeft A H W N C' U).toLinearEquiv.toLinearMap.comp
        (TensorProduct.map (1 : Semantics.Operator (Semantics.CompositeSystem A H)) K) =
      (TensorProduct.map (1 : Semantics.Operator (Semantics.CompositeSystem A W))
        (TensorProduct.map (1 : Semantics.Operator N) K)).comp
        (isotypicSectorBlockTransportLeft A H W N C U).toLinearEquiv.toLinearMap := by
  have hAssoc :
      (tensorAssociatorUnitary W N C').toLinearEquiv.toLinearMap.comp
          (TensorProduct.map (1 : Semantics.Operator (Semantics.CompositeSystem W N)) K) =
        (TensorProduct.map (1 : Semantics.Operator W)
          (TensorProduct.map (1 : Semantics.Operator N) K)).comp
          (tensorAssociatorUnitary W N C).toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro vector
    induction vector using TensorProduct.induction_on with
    | zero => simp
    | tmul middle exterior =>
        induction middle using TensorProduct.induction_on with
        | zero => simp
        | tmul left right => rfl
        | add first second hfirst hsecond =>
            simpa only [TensorProduct.add_tmul, map_add] using
              congrArg₂ (· + ·) hfirst hsecond
    | add first second hfirst hsecond =>
        simpa only [map_add] using congrArg₂ (· + ·) hfirst hsecond
  have hAssocSymm :
      ((tensorAssociatorUnitary A W (Semantics.CompositeSystem N C')).symm.toLinearEquiv.toLinearMap).comp
          (TensorProduct.map (1 : Semantics.Operator A)
            (TensorProduct.map (1 : Semantics.Operator W)
              (TensorProduct.map (1 : Semantics.Operator N) K))) =
        (TensorProduct.map (1 : Semantics.Operator (Semantics.CompositeSystem A W))
          (TensorProduct.map (1 : Semantics.Operator N) K)).comp
          ((tensorAssociatorUnitary A W
            (Semantics.CompositeSystem N C)).symm.toLinearEquiv.toLinearMap) := by
    apply LinearMap.ext
    intro vector
    induction vector using TensorProduct.induction_on with
    | zero => simp
    | tmul left middle =>
        induction middle using TensorProduct.induction_on with
        | zero => simp
        | tmul right exterior => rfl
        | add first second hfirst hsecond =>
            simpa only [TensorProduct.tmul_add, map_add] using
              congrArg₂ (· + ·) hfirst hsecond
    | add first second hfirst hsecond =>
        simpa only [map_add] using congrArg₂ (· + ·) hfirst hsecond
  apply LinearMap.ext
  intro vector
  induction vector using TensorProduct.induction_on with
  | zero => simp
  | tmul middle exterior =>
      induction middle using TensorProduct.induction_on with
      | zero => simp
      | tmul interior sectorVector =>
          let z : Semantics.CompositeSystem W N := U.toLinearEquiv sectorVector
          have hinner :
              (TensorProduct.assoc Complex W N C') (z ⊗ₜ[Complex] K exterior) =
                (TensorProduct.map (1 : Semantics.Operator W)
                  (TensorProduct.map (1 : Semantics.Operator N) K))
                  ((TensorProduct.assoc Complex W N C) (z ⊗ₜ[Complex] exterior)) := by
            have h := congrArg (fun F => F (z ⊗ₜ[Complex] exterior)) hAssoc
            simpa [tensorAssociatorUnitary, LinearMap.comp_apply] using h
          have houter :
              (TensorProduct.assoc Complex A W (Semantics.CompositeSystem N C')).symm
                  (interior ⊗ₜ[Complex]
                    (TensorProduct.map (1 : Semantics.Operator W)
                      (TensorProduct.map (1 : Semantics.Operator N) K))
                    ((TensorProduct.assoc Complex W N C) (z ⊗ₜ[Complex] exterior))) =
                (TensorProduct.map (1 : Semantics.Operator (Semantics.CompositeSystem A W))
                  (TensorProduct.map (1 : Semantics.Operator N) K))
                  ((TensorProduct.assoc Complex A W (Semantics.CompositeSystem N C)).symm
                    (interior ⊗ₜ[Complex]
                      (TensorProduct.assoc Complex W N C) (z ⊗ₜ[Complex] exterior))) := by
            have h := congrArg (fun F =>
                F (interior ⊗ₜ[Complex]
                  (TensorProduct.assoc Complex W N C) (z ⊗ₜ[Complex] exterior))) hAssocSymm
            simpa [tensorAssociatorUnitary, LinearMap.comp_apply] using h
          change
            (TensorProduct.assoc Complex A W (Semantics.CompositeSystem N C')).symm
                (interior ⊗ₜ[Complex]
                  (TensorProduct.assoc Complex W N C')
                    (z ⊗ₜ[Complex] K exterior)) =
              (TensorProduct.map (1 : Semantics.Operator (Semantics.CompositeSystem A W))
                (TensorProduct.map (1 : Semantics.Operator N) K))
                ((TensorProduct.assoc Complex A W (Semantics.CompositeSystem N C)).symm
                  (interior ⊗ₜ[Complex]
                    (TensorProduct.assoc Complex W N C) (z ⊗ₜ[Complex] exterior)))
          calc
            _ = (TensorProduct.assoc Complex A W (Semantics.CompositeSystem N C')).symm
                (interior ⊗ₜ[Complex]
                  (TensorProduct.map (1 : Semantics.Operator W)
                    (TensorProduct.map (1 : Semantics.Operator N) K))
                    ((TensorProduct.assoc Complex W N C) (z ⊗ₜ[Complex] exterior))) := by
              rw [hinner]
            _ = _ := houter
      | add first second hfirst hsecond =>
          simpa only [TensorProduct.add_tmul, map_add] using
            congrArg₂ (· + ·) hfirst hsecond
  | add first second hfirst hsecond =>
      simpa only [map_add] using congrArg₂ (· + ·) hfirst hsecond
end QEC.Bounds.BPTCommutingProjectorModel
