-- Prove2me | solution 1 for QEC.Distillation.Triorthogonal.BH12Protocol.errorBranchState_eq_ambientEncodingIsometry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T21:48:08.722717+00:00
-- url     : https://prove2.me/submissions/6d0e04db-1c5a-4846-a6e9-e7091b5ae12c

import Definitions.hex_fa.hex_b8.Def_QEC_Distillation_Triorthogonal_EvenFamily
import Definitions.hex_8e.hex_f8.Def_QEC_Distillation_Triorthogonal_NoisyInjection
import Definitions.hex_d9.hex_a5.Def_QEC_Coding_Stabilizer_JointMeasurement
import Definitions.hex_9f.hex_b8.Def_QEC_Semantics_Core_Subsystem
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_9f.hex_cd.Thm_QEC_Coding_PauliSymplectic_jointStabilizerConditionalDensity_toOperator
import Theorems.hex_f0.hex_b1.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_kraus
import Theorems.hex_78.hex_f2.Thm_QEC_Coding_PauliSymplectic_jointStabilizerInstrument_observe
import Theorems.hex_16.hex_89.Thm_QEC_Coding_PauliSymplectic_stabilizerConditionalDensity_toOperator
import Theorems.hex_9a.hex_91.Thm_QEC_Coding_PauliSymplectic_stabilizerInstrument_kraus
import Theorems.hex_49.hex_58.Thm_QEC_Coding_PauliSymplectic_stabilizerInstrument_observe
import Theorems.hex_fe.hex_e4.Thm_QEC_Coding_PauliSymplectic_toHermitianQubitOperator_apply
import Theorems.hex_02.hex_ff.Thm_QEC_Coding_PauliSymplectic_toHermitianQubitOperator_binaryOne
import Theorems.hex_3d.hex_25.Thm_QEC_Distillation_DistillationRun_postprocess_conditionalOutput
import Theorems.hex_7a.hex_ed.Thm_QEC_Distillation_DistillationRun_postprocess_successProbability
import Theorems.hex_d0.hex_82.Thm_QEC_Distillation_EncodedCode_ImplementsLogicalGate_symm
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_0d.hex_ec.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_apply
import Theorems.hex_11.hex_36.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_symm_apply
import Theorems.hex_c6.hex_d9.Thm_QEC_Distillation_OneQubitMagic_phaseShiftTransport_apply
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_f4.hex_d3.Thm_QEC_Distillation_Triorthogonal_BH12EvenFamily_coe_extensionCoefficientLinearEquiv_apply
import Theorems.hex_be.hex_27.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_bitstringWordEquiv_reducedLogicalBits
import Theorems.hex_6c.hex_01.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_correctedAllSiteT_apply
import Theorems.hex_f0.hex_06.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encodedCode_code
import Theorems.hex_d0.hex_ec.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encodedCode_encoding
import Theorems.hex_d1.hex_97.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encodedMagicState_apply_of_mem
import Theorems.hex_f4.hex_4e.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encodedMagicState_apply_of_not_mem
import Theorems.hex_b9.hex_c0.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encoding_apply_of_mem
import Theorems.hex_a5.hex_38.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_encoding_apply_of_not_mem
import Theorems.hex_76.hex_69.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalComputationalState_apply
import Theorems.hex_ab.hex_d6.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalMagicState_apply
import Theorems.hex_9d.hex_6f.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_logicalPlusState_apply
import Theorems.hex_87.hex_f4.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_oddWordLinearEquivLogicalQuotient_apply
import Theorems.hex_31.hex_c2.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_physicalCliffordCorrection_apply
import Theorems.hex_c2.hex_a8.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_rowCoefficientMap_reducedCombination
import Theorems.hex_c5.hex_f6.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_wordListXor_reducedWordList
import Theorems.hex_75.hex_33.Thm_QEC_Distillation_Triorthogonal_BinaryRowFamily_wordTriplePairing_zero_left
import Theorems.hex_e7.hex_a3.Thm_QEC_Distillation_Triorthogonal_CliffordCorrectionAtom_realized_apply
import Theorems.hex_44.hex_7c.Thm_QEC_Distillation_Triorthogonal_atomAngleSum_append
import Theorems.hex_10.hex_9b.Thm_QEC_Distillation_Triorthogonal_cliffordCorrection_apply
import Theorems.hex_fc.hex_90.Thm_QEC_Semantics_DensityOperator_convexCombination_toOperator
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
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
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerConditionalDensity_toOperator
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerInstrument_kraus
attribute [local simp] QEC.Coding.PauliSymplectic.jointStabilizerInstrument_observe
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerConditionalDensity_toOperator
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerInstrument_kraus
attribute [local simp] QEC.Coding.PauliSymplectic.stabilizerInstrument_observe
attribute [local simp] QEC.Coding.PauliSymplectic.toHermitianQubitOperator_apply
attribute [local simp] QEC.Coding.PauliSymplectic.toHermitianQubitOperator_binaryOne
attribute [local simp] QEC.Distillation.DistillationRun.postprocess_conditionalOutput
attribute [local simp] QEC.Distillation.DistillationRun.postprocess_successProbability
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftTransport_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Distillation.Triorthogonal.BH12EvenFamily.coe_extensionCoefficientLinearEquiv_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.bitstringWordEquiv_reducedLogicalBits
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.correctedAllSiteT_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.encodedCode_code
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.encodedCode_encoding
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalComputationalState_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalMagicState_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.logicalPlusState_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.oddWordLinearEquivLogicalQuotient_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.physicalCliffordCorrection_apply
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.rowCoefficientMap_reducedCombination
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.wordListXor_reducedWordList
attribute [local simp] QEC.Distillation.Triorthogonal.BinaryRowFamily.wordTriplePairing_zero_left
attribute [local simp] QEC.Distillation.Triorthogonal.CliffordCorrectionAtom.realized_apply
attribute [local simp] QEC.Distillation.Triorthogonal.atomAngleSum_append
attribute [local simp] QEC.Distillation.Triorthogonal.cliffordCorrection_apply
attribute [local simp] QEC.Semantics.DensityOperator.convexCombination_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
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


section
noncomputable section
namespace QEC
namespace Distillation
namespace Triorthogonal
namespace BH12Protocol
open Semantics
open Coding
open Coding.PauliSymplectic
open BH12EvenFamily
open BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
set_option maxHeartbeats 800000 in
private theorem acceptedError_pairing_encodingLabel {q : Nat}
    {error : PhysicalError q} (haccept : Accepts error)
    (bits : Qubit.Bitstring (Column q))
    (hbits : bitstringWordEquiv (Column q) bits ∈
      (family q).rowCode.dual.dual.carrier) :
    wordPairing error (bitstringWordEquiv (Column q) bits) =
      wordPairing (logicalErrorWord error)
        (bitstringWordEquiv (OddRow q)
          ((family q).logicalBasisEquivLogicalQuotient (isTriorthogonal q) |>.symm
            (Submodule.Quotient.mk
              ⟨bitstringWordEquiv (Column q) bits, hbits⟩))) := by
  let label : Qubit.Bitstring (OddRow q) :=
    (family q).logicalBasisEquivLogicalQuotient (isTriorthogonal q) |>.symm
      (Submodule.Quotient.mk
        ⟨bitstringWordEquiv (Column q) bits, hbits⟩)
  have hquotient :
      (family q).oddWordToLogicalQuotient
          (bitstringWordEquiv (OddRow q) label) =
        Submodule.Quotient.mk
          ⟨bitstringWordEquiv (Column q) bits, hbits⟩ := by
    change (family q).logicalBasisEquivLogicalQuotient
      (isTriorthogonal q) label = _
    exact Equiv.apply_symm_apply _ _
  have heven :=
    (Submodule.Quotient.eq
      (PauliSymplectic.binaryCSSXCodeInZDual
        (family q).evenCode (family q).rowCode.dual)).mp hquotient
  change (family q).oddCombination
      (bitstringWordEquiv (OddRow q) label) -
        bitstringWordEquiv (Column q) bits ∈
      (family q).evenCode.carrier at heven
  have horth :
      wordPairing error
          ((family q).oddCombination
            (bitstringWordEquiv (OddRow q) label) -
              bitstringWordEquiv (Column q) bits) = 0 :=
    (family q).evenCode.orthogonal_of_mem_dual
      ((accepts_iff_mem_evenCode_dual error).mp haccept) heven
  rw [(wordPairing error).map_sub] at horth
  have hphysical :
      wordPairing error (bitstringWordEquiv (Column q) bits) =
        wordPairing error
          ((family q).oddCombination
            (bitstringWordEquiv (OddRow q) label)) :=
    (sub_eq_zero.mp horth).symm
  change wordPairing error (bitstringWordEquiv (Column q) bits) =
    wordPairing (logicalErrorWord error)
      (bitstringWordEquiv (OddRow q) label)
  rw [hphysical, BinaryRowFamily.oddCombination_apply]
  rw [map_sum]
  simp_rw [map_smul]
  rw [wordPairing_apply, dotProduct]
  apply Finset.sum_congr rfl
  intro a _ha
  change (bitstringWordEquiv (OddRow q) label) a *
      wordPairing error (oddWord a) =
    logicalErrorWord error a *
      (bitstringWordEquiv (OddRow q) label) a
  rw [logicalErrorWord]
  ring
end BH12Protocol
end Triorthogonal
end Distillation
end QEC
end
end

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.Triorthogonal
open QEC.Distillation.Triorthogonal.BH12Protocol
open Semantics
open Coding
open Coding.PauliSymplectic
open BH12EvenFamily
open BH12NoisyInjection
open scoped BigOperators
attribute [local instance 100] Fintype.ofFinite
universe u
namespace QEC.Distillation.Triorthogonal.BH12Protocol
theorem _root_.solution {q : Nat}
    (error : PhysicalError q) (haccept : Accepts error) :
    errorBranchState error =
      ambientEncodingIsometry q (logicalErrorState (logicalErrorWord error)) := by
  ext bits
  by_cases hbits : bitstringWordEquiv (Column q) bits ∈
      (family q).rowCode.dual.dual.carrier
  · simp only [errorBranchState, logicalErrorState,
      ambientEncodingIsometry_apply]
    rw [toQubitOperator_apply]
    simp only [cssZCheck, binaryPhaseScalar, xSupport, zSupport,
      binarySupport_zero, Qubit.flipSupport_empty, if_true, one_mul]
    rw [
      (family q).encodedMagicState_apply_of_mem
        (isTriorthogonal q) hbits,
      (family q).encoding_apply_of_mem
        (isTriorthogonal q) _ hbits,
      toQubitOperator_apply]
    simp only [binaryPhaseScalar, xSupport, zSupport,
      binarySupport_zero, Qubit.flipSupport_empty, if_true, one_mul,
      BinaryRowFamily.logicalMagicState_apply]
    rw [zSupportPhase_eq_binaryPhaseScalar_wordPairing,
      zSupportPhase_eq_binaryPhaseScalar_wordPairing,
      acceptedError_pairing_encodingLabel haccept bits hbits]
    ring
  · simp only [errorBranchState, logicalErrorState,
      ambientEncodingIsometry_apply]
    rw [toQubitOperator_apply]
    simp only [cssZCheck, binaryPhaseScalar, xSupport, zSupport,
      binarySupport_zero, Qubit.flipSupport_empty, if_true, one_mul]
    rw [
      (family q).encodedMagicState_apply_of_not_mem
        (isTriorthogonal q) hbits,
      (family q).encoding_apply_of_not_mem
        (isTriorthogonal q) _ hbits]
    simp
end QEC.Distillation.Triorthogonal.BH12Protocol
