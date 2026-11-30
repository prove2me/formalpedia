-- Prove2me | solution 1 for QEC.Semantics.QuditSubsystem.erasureRecovery_implies_selectedReferenceMarginal_factorizes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T14:12:37.271318+00:00
-- url     : https://prove2.me/submissions/e6a9af3a-2ab4-427c-a3bb-140631334687

import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_13.hex_64.Def_QEC_Semantics_ErrorCorrection_QuditReplacement
import Definitions.hex_8d.hex_6e.Def_QEC_Semantics_ErrorCorrection_KLRecovery
import Definitions.hex_0c.hex_6e.Def_QEC_Semantics_ErrorCorrection_Detectability
import Definitions.hex_f5.hex_96.Def_QEC_Semantics_ErrorCorrection_ReferenceDecoupling
import Theorems.hex_8b.hex_54.Thm_QEC_Semantics_QuditSubsystem_rightTensorCoefficients_mem_carrier_of_rightMarginal_supportedOn
import Theorems.hex_90.hex_c4.Thm_QEC_Semantics_QuditSubsystem_selectedPartialTraceFromRegister_rankOne_eq_smul_selectedMarginal
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_dc.hex_18.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceMarginal_pureDensity_toOperator_sum
import Theorems.hex_ee.hex_2e.Thm_QEC_Semantics_QuditSubsystem_tensorMap_sum_right_reference
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_eb.hex_ff.Thm_QEC_Semantics_DensityOperator_ext_toOperator
import Theorems.hex_5f.hex_e7.Thm_QEC_Semantics_DensityOperator_leftMarginal_pureDensity_toOperator_sum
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
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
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
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.registerFactorizationWithReference_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open Classical
open DensityOperator
open scoped BigOperators ComplexOrder TensorProduct
universe u v w
open QEC.Semantics.QuditSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {q : ι → Nat}
namespace QEC.Semantics.QuditSubsystem
theorem _root_.solution
    (S : QuditSubsystem q) (C : QuantumCode (Qudit.QuditRegister q))
    (recovery : QuantumChannel S.complementSystem (Qudit.QuditRegister q))
    (hcorrect : Correctable (Qudit.QuditRegister q) S.complementSystem C
      S.erasureChannelFromRegister recovery)
    (rho : DensityOperator (Qudit.QuditRegister q))
    (hsupported : DensityOperator.SupportedOn C rho)
    (Ref : Type u) [NormedAddCommGroup Ref] [InnerProductSpace Complex Ref]
    [FiniteQuantumSystem Ref]
    (purification : DensityOperator.FinitePurification rho Ref) :
    S.selectedReferenceMarginal Ref
      (pureDensity purification.vector purification.normSq_one) =
      tensorDensity (S.selectedPartialTraceFromRegister.mapDensity rho)
        (leftMarginal (pureDensity purification.vector purification.normSq_one)) := by
  classical
  let psi := purification.vector
  have hpsi : ‖psi‖ ^ 2 = 1 := purification.normSq_one
  have hright : (rightMarginal (pureDensity psi hpsi)).toOperator = rho.toOperator := by
    simpa [psi] using purification.rightMarginal_eq
  have hpure_supported : DensityOperator.SupportedOn C (rightMarginal (pureDensity psi hpsi)) := by
    intro z
    rw [hright]
    exact hsupported z
  let b := stdOrthonormalBasis Complex Ref
  have hcoefficient (i : Fin (Module.finrank Complex Ref)) :
      rightTensorCoefficients b psi i ∈ C.carrier :=
    rightTensorCoefficients_mem_carrier_of_rightMarginal_supportedOn C b psi hpsi
      hpure_supported i
  apply DensityOperator.ext_toOperator
  change (S.selectedReferenceMarginal Ref (pureDensity psi hpsi)).toOperator = _
  rw [S.selectedReferenceMarginal_pureDensity_toOperator_sum Ref b psi hpsi]
  rw [tensorDensity_toOperator, leftMarginal_pureDensity_toOperator_sum b psi hpsi]
  change (∑ i, ∑ j,
    TensorProduct.map
      (S.selectedPartialTraceFromRegister
        (InnerProductSpace.rankOne Complex (rightTensorCoefficients b psi i)
          (rightTensorCoefficients b psi j)).toLinearMap)
      (InnerProductSpace.rankOne Complex (b i) (b j)).toLinearMap) = _
  calc
    (∑ i, ∑ j,
      TensorProduct.map
        (S.selectedPartialTraceFromRegister
          (InnerProductSpace.rankOne Complex (rightTensorCoefficients b psi i)
            (rightTensorCoefficients b psi j)).toLinearMap)
        (InnerProductSpace.rankOne Complex (b i) (b j)).toLinearMap) =
        ∑ i, ∑ j,
          (inner Complex (rightTensorCoefficients b psi j)
            (rightTensorCoefficients b psi i)) •
            TensorProduct.map (S.selectedPartialTraceFromRegister rho.toOperator)
              (InnerProductSpace.rankOne Complex (b i) (b j)).toLinearMap := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [S.selectedPartialTraceFromRegister_rankOne_eq_smul_selectedMarginal
            C recovery hcorrect rho hsupported
            (rightTensorCoefficients b psi i) (rightTensorCoefficients b psi j)
            (hcoefficient i) (hcoefficient j)]
          rw [TensorProduct.map_smul_left]
    _ = TensorProduct.map (S.selectedPartialTraceFromRegister rho.toOperator)
        (∑ i, ∑ j,
          (inner Complex (rightTensorCoefficients b psi j)
            (rightTensorCoefficients b psi i)) •
            (InnerProductSpace.rankOne Complex (b i) (b j)).toLinearMap) := by
          symm
          rw [tensorMap_sum_right_reference]
          apply Finset.sum_congr rfl
          intro i _
          rw [tensorMap_sum_right_reference]
          apply Finset.sum_congr rfl
          intro j _
          rw [TensorProduct.map_smul_right]
end QEC.Semantics.QuditSubsystem
