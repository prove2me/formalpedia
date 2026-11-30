-- Prove2me | solution 1 for QEC.Bounds.BPTCommutingProjectorModel.isSymmetricProjection_of_isometric_compression_commuting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T14:27:31.686708+00:00
-- url     : https://prove2.me/submissions/aab4f541-513d-42c1-be28-23412240eb66

import Definitions.hex_8b.hex_9d.Def_QEC_Bounds_BPTDisentangling_SecondCut_Transport
import Definitions.hex_4c.hex_93.Def_QEC_Bounds_BPTDisentangling_SecondCut_Projection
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
    {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [Semantics.FiniteQuantumSystem H] [NormedAddCommGroup K]
    [InnerProductSpace Complex K] [Semantics.FiniteQuantumSystem K]
    (J : H →ₗ[Complex] K) (Jadj : K →ₗ[Complex] H)
    (P : Semantics.Operator K)
    (hJadj : Jadj.comp J = (1 : Semantics.Operator H))
    (hJadj_eq : LinearMap.adjoint J = Jadj)
    (hP : P.IsSymmetricProjection)
    (hcommute : Commute P (J.comp Jadj)) :
    (Jadj.comp (P.comp J)).IsSymmetricProjection := by
  let S : Semantics.Operator K := J.comp Jadj
  have hSP : S.comp P = P.comp S := by
    simpa [S, Module.End.mul_eq_comp] using hcommute.eq.symm
  have hSJ : S.comp J = J := by
    calc
      S.comp J = (J.comp Jadj).comp J := by rfl
      _ = J.comp (Jadj.comp J) := by rw [LinearMap.comp_assoc]
      _ = J.comp (1 : Semantics.Operator H) := by rw [hJadj]
      _ = J := by
        apply LinearMap.ext
        intro vector
        rfl
  constructor
  · apply LinearMap.ext
    intro x
    have hSPx : S (P (J x)) = P (S (J x)) := by
      have h := congrArg (fun T : Semantics.Operator K => T (J x)) hSP
      simpa only [LinearMap.comp_apply] using h
    have hPP : P.comp P = P := by
      exact hP.isIdempotentElem
    have hPPx : P (P (S (J x))) = P (S (J x)) := by
      have h := congrArg (fun T : Semantics.Operator K => T (S (J x))) hPP
      simpa only [LinearMap.comp_apply] using h
    have hSJx : S (J x) = J x := by
      have h := congrArg (fun T : H →ₗ[Complex] K => T x) hSJ
      simpa only [LinearMap.comp_apply] using h
    change Jadj (P (S (P (J x)))) = Jadj (P (J x))
    calc
      Jadj (P (S (P (J x)))) = Jadj (P (P (S (J x)))) :=
        congrArg (fun y => Jadj (P y)) hSPx
      _ = Jadj (P (S (J x))) := congrArg Jadj hPPx
      _ = Jadj (P (J x)) := congrArg (fun y => Jadj (P y)) hSJx
  · apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mpr
    apply LinearMap.isSelfAdjoint_iff'.mpr
    have hadjJadj : LinearMap.adjoint Jadj = J := by
      calc
        LinearMap.adjoint Jadj = LinearMap.adjoint (LinearMap.adjoint J) := by
          rw [hJadj_eq]
        _ = J := LinearMap.adjoint_adjoint J
    calc
      LinearMap.adjoint (Jadj.comp (P.comp J)) =
          (LinearMap.adjoint J).comp
            ((LinearMap.adjoint P).comp (LinearMap.adjoint Jadj)) := by
        simp only [LinearMap.adjoint_comp, LinearMap.comp_assoc]
      _ = Jadj.comp (P.comp J) := by
        simp only [hJadj_eq, hP.isSymmetric.adjoint_eq, hadjJadj]
end QEC.Bounds.BPTCommutingProjectorModel
