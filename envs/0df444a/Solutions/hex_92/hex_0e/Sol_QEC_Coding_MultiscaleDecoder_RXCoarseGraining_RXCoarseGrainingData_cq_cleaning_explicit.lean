-- Prove2me | solution 1 for QEC.Coding.MultiscaleDecoder.RXCoarseGraining.RXCoarseGrainingData.cq_cleaning_explicit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T13:58:53.821868+00:00
-- url     : https://prove2.me/submissions/f62efb75-0744-4d63-8ced-998f19966bc6

import Definitions.hex_53.hex_5d.Def_QEC_Coding_FourDimensionalToricCode_Decoder_RXLocalCleaning
import Definitions.hex_6d.hex_ab.Def_QEC_Coding_FourDimensionalToricCode_Decoder_RXCoarseGraining
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_b8.hex_d8.Thm_QEC_Coding_HammingWeight_add_le
import Theorems.hex_35.hex_19.Thm_QEC_Coding_MultiscaleDecoder_HammingWeight_univ_sum_le
import Theorems.hex_92.hex_f8.Thm_QEC_Coding_MultiscaleDecoder_RXSupportDecomposition_cq_local_part_weight
import Theorems.hex_11.hex_5c.Thm_QEC_Coding_MultiscaleDecoder_RXSupportDecomposition_cq_partition
import Theorems.hex_78.hex_0c.Thm_QEC_Coding_MultiscaleDecoder_RXSupportDecomposition_cq_residual_local_weight
import Theorems.hex_cc.hex_7c.Thm_QEC_Coding_MultiscaleDecoder_historicalZeroSyndromeInput_supportFitsRadiusTwo
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_c0.hex_85.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_interactionLength_sym2_mk
import Theorems.hex_45.hex_cc.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_63.hex_5a.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_diag_not_mem_fixedGeneratorInteractions
import Theorems.hex_9e.hex_ab.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
import Theorems.hex_1f.hex_70.Thm_QEC_Coding_StabilizerCode_BinaryStabilizerPresentation_sym2_mk_mem_interactionsAtLengthAtLeast_iff
import Theorems.hex_4a.hex_89.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorOperator_adjoint_eq_self
import Theorems.hex_1e.hex_6a.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_generatorSupport_eq_support
import Theorems.hex_fd.hex_82.Thm_QEC_Coding_StabilizerCode_LocalStabilizerHamiltonian_term_adjoint_eq_self
import Theorems.hex_c4.hex_f5.Thm_QEC_Locality_MarkedSeparatorSpine_exposedSide_stop
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm
import Theorems.hex_35.hex_29.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridCellQubits_iff
import Theorems.hex_96.hex_14.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_gridOccupiedCells_iff
import Theorems.hex_27.hex_68.Thm_QEC_Locality_UnitSeparatedEmbedding2D_mem_qubitsInRectangle_iff
import Theorems.hex_78.hex_fd.Thm_QEC_Locality_centeredRectangleClippedGrowthRadius_zero
import Theorems.hex_43.hex_40.Thm_QEC_Locality_mem_centeredRectangleQubits_iff
import Theorems.hex_b8.hex_cf.Thm_QEC_Locality_mem_longInteractionEndpointQubits_iff
import Theorems.hex_7a.hex_45.Thm_QEC_Locality_mem_longNeighborsOf_iff
import Theorems.hex_3d.hex_e8.Thm_QEC_Locality_mem_squareQubits_iff
import Theorems.hex_c9.hex_3a.Thm_QEC_Locality_squareGrowthRadius_succ_sub
import Theorems.hex_11.hex_7e.Thm_QEC_Locality_squareGrowthRadius_zero
import Theorems.hex_81.hex_5a.Thm_QEC_QLDPC_CheckIncidence_mem_checkSupport
import Theorems.hex_70.hex_b2.Thm_QEC_QLDPC_CheckIncidence_mem_variableSupport
import Theorems.hex_6f.hex_d0.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inl
import Theorems.hex_56.hex_1b.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_checkSupport_inr
import Theorems.hex_60.hex_55.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inl
import Theorems.hex_d6.hex_a3.Thm_QEC_QLDPC_chainComplexBoundaryIncidence_incident_inr
import Theorems.hex_de.hex_26.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_eq_checkSupport
import Theorems.hex_5f.hex_32.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inl
import Theorems.hex_e8.hex_fb.Thm_QEC_QLDPC_chainComplexCSSRowCheck_support_inr
import Theorems.hex_65.hex_ff.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inl
import Theorems.hex_60.hex_4a.Thm_QEC_QLDPC_chainComplexCSSRowCheck_weight_inr
import Theorems.hex_3e.hex_35.Thm_QEC_QLDPC_mem_chainComplexCSSRowChecks
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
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
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.MultiscaleDecoder.historicalZeroSyndromeInput_supportFitsRadiusTwo
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.interactionLength_sym2_mk
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_diag_not_mem_fixedGeneratorInteractions
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_fixedGeneratorInteractions_iff_actual_support
attribute [local simp] QEC.Coding.StabilizerCode.BinaryStabilizerPresentation.sym2_mk_mem_interactionsAtLengthAtLeast_iff
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorOperator_adjoint_eq_self
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.generatorSupport_eq_support
attribute [local simp] QEC.Coding.StabilizerCode.LocalStabilizerHamiltonian.term_adjoint_eq_self
attribute [local simp] QEC.Locality.MarkedSeparatorSpine.exposedSide_stop
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridCellQubits_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_gridOccupiedCells_iff
attribute [local simp] QEC.Locality.UnitSeparatedEmbedding2D.mem_qubitsInRectangle_iff
attribute [local simp] QEC.Locality.centeredRectangleClippedGrowthRadius_zero
attribute [local simp] QEC.Locality.mem_centeredRectangleQubits_iff
attribute [local simp] QEC.Locality.mem_longInteractionEndpointQubits_iff
attribute [local simp] QEC.Locality.mem_longNeighborsOf_iff
attribute [local simp] QEC.Locality.mem_squareQubits_iff
attribute [local simp] QEC.Locality.squareGrowthRadius_succ_sub
attribute [local simp] QEC.Locality.squareGrowthRadius_zero
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_checkSupport
attribute [local simp] QEC.QLDPC.CheckIncidence.mem_variableSupport
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_checkSupport_inr
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inl
attribute [local simp] QEC.QLDPC.chainComplexBoundaryIncidence_incident_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_eq_checkSupport
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_support_inr
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inl
attribute [local simp] QEC.QLDPC.chainComplexCSSRowCheck_weight_inr
attribute [local simp] QEC.QLDPC.mem_chainComplexCSSRowChecks
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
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
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


section
namespace QEC
namespace Coding
namespace MultiscaleDecoder
namespace RXCoarseGraining
open scoped BigOperators
universe u v
variable {depth : Nat}
variable {C0 C1 C2 : LevelIndex depth → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)]
  [∀ i, Fintype (C2 i)]
variable [∀ i, DecidableEq (C1 i)] [∀ i, DecidableEq (C2 i)]
variable {D : BDL26DecoderData depth C0 C1 C2}
variable {i : StepIndex depth}
namespace RXCoarseGrainingData
variable {D : BDL26DecoderData depth C0 C1 C2} {i : StepIndex depth}
variable {X Q Z : Type v} [Fintype X] [DecidableEq X]
  [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]
variable {X0 : X → Type u} {Q0 : Q → Type u}
variable {Z0 : Z → Type u} {Z1 : Z → Type u} {Z2 : Z → Type u}
variable [∀ x, Fintype (X0 x)] [∀ q, Fintype (Q0 q)]
variable [∀ z, Fintype (Z0 z)] [∀ z, Fintype (Z1 z)] [∀ z, Fintype (Z2 z)]
variable {Lx : LocalComplexData X (C2 i.succ) (C1 i.succ)}
variable {Lq : LocalComplexData Q (C2 i.succ) (C1 i.succ)}
variable {Lz : LocalComplexData Z (C2 i.succ) (C1 i.succ)}
variable (A : RXCoarseGrainingData (X := X) (Q := Q) (Z := Z)
  (X0 := X0) (Q0 := Q0) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2) D i Lx Lq Lz)
private theorem cqWitnessRG_spec
    (A : RXCoarseGrainingData (X := X) (Q := Q) (Z := Z)
      (X0 := X0) (Q0 := Q0) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2)
      D i Lx Lq Lz)
    (sigma : D.family.Cochain2 i.succ)
    (hlocal : ∀ q, restrictWordLinear (Lq.syndromeRegion q) sigma ∈
      LinearMap.range (A.contract.rx_local_complexes.cqDelta1 q)) :
    ∀ q,
      A.contract.rx_local_complexes.cqDelta1 q (cqWitnessRG A sigma hlocal q) =
        restrictWordLinear (Lq.syndromeRegion q) sigma ∧
      HammingWeight (A.contract.support_decomposition.cqFlow q
        (cqWitnessRG A sigma hlocal q)) ≤
        HammingWeight (restrictWordLinear (Lq.syndromeRegion q) sigma) := by
  intro q
  exact Classical.choose_spec (A.contract.local_boundary_weight_budgets.cq q
    (restrictWordLinear (Lq.syndromeRegion q) sigma) (hlocal q))
end RXCoarseGrainingData
end RXCoarseGraining
end MultiscaleDecoder
end Coding
end QEC
namespace QEC.Coding.MultiscaleDecoder.RXCoarseGraining
open scoped BigOperators
universe u v
variable {depth : Nat}
variable {C0 C1 C2 : LevelIndex depth → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)]
  [∀ i, Fintype (C2 i)]
variable [∀ i, DecidableEq (C1 i)] [∀ i, DecidableEq (C2 i)]
variable {D : BDL26DecoderData depth C0 C1 C2}
variable {i : StepIndex depth}
variable {X Q Z : Type v} [Fintype X] [DecidableEq X]
  [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]
variable {X0 : X → Type u} {Q0 : Q → Type u}
variable {Z0 : Z → Type u} {Z1 : Z → Type u} {Z2 : Z → Type u}
variable [∀ x, Fintype (X0 x)] [∀ q, Fintype (Q0 q)]
variable [∀ z, Fintype (Z0 z)] [∀ z, Fintype (Z1 z)] [∀ z, Fintype (Z2 z)]
variable {Lx : LocalComplexData X (C2 i.succ) (C1 i.succ)}
variable {Lq : LocalComplexData Q (C2 i.succ) (C1 i.succ)}
variable {Lz : LocalComplexData Z (C2 i.succ) (C1 i.succ)}
namespace RXCoarseGrainingData
end RXCoarseGrainingData
end QEC.Coding.MultiscaleDecoder.RXCoarseGraining
end

set_option autoImplicit false
open QEC
open QEC.Coding
open QEC.Coding.MultiscaleDecoder
open QEC.Coding.MultiscaleDecoder.RXCoarseGraining
open scoped BigOperators
universe u v
variable {depth : Nat}
variable {C0 C1 C2 : LevelIndex depth → Type u}
variable [∀ i, Fintype (C0 i)] [∀ i, Fintype (C1 i)]
  [∀ i, Fintype (C2 i)]
variable [∀ i, DecidableEq (C1 i)] [∀ i, DecidableEq (C2 i)]
variable {D : BDL26DecoderData depth C0 C1 C2}
variable {i : StepIndex depth}
open QEC.Coding.MultiscaleDecoder.RXCoarseGraining.RXCoarseGrainingData
variable {D : BDL26DecoderData depth C0 C1 C2} {i : StepIndex depth}
variable {X Q Z : Type v} [Fintype X] [DecidableEq X]
  [Fintype Q] [DecidableEq Q] [Fintype Z] [DecidableEq Z]
variable {X0 : X → Type u} {Q0 : Q → Type u}
variable {Z0 : Z → Type u} {Z1 : Z → Type u} {Z2 : Z → Type u}
variable [∀ x, Fintype (X0 x)] [∀ q, Fintype (Q0 q)]
variable [∀ z, Fintype (Z0 z)] [∀ z, Fintype (Z1 z)] [∀ z, Fintype (Z2 z)]
variable {Lx : LocalComplexData X (C2 i.succ) (C1 i.succ)}
variable {Lq : LocalComplexData Q (C2 i.succ) (C1 i.succ)}
variable {Lz : LocalComplexData Z (C2 i.succ) (C1 i.succ)}
variable (A : RXCoarseGrainingData (X := X) (Q := Q) (Z := Z)
  (X0 := X0) (Q0 := Q0) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2) D i Lx Lq Lz)
namespace QEC.Coding.MultiscaleDecoder.RXCoarseGraining.RXCoarseGrainingData
theorem _root_.solution
    (A : RXCoarseGrainingData (X := X) (Q := Q) (Z := Z)
      (X0 := X0) (Q0 := Q0) (Z0 := Z0) (Z1 := Z1) (Z2 := Z2)
      D i Lx Lq Lz)
    (sigma : D.family.Cochain2 i.succ)
    (hlocal : ∀ q, restrictWordLinear (Lq.syndromeRegion q) sigma ∈
      LinearMap.range (A.contract.rx_local_complexes.cqDelta1 q))
    (hX : ∀ p ∈ A.xSector, sigma p = 0) :
    HammingWeight (sigma + D.family.coboundary1 i.succ
        (cqCorrectionRG A sigma hlocal)) ≤ HammingWeight sigma ∧
    (∀ p ∈ A.qSector,
      (sigma + D.family.coboundary1 i.succ
        (cqCorrectionRG A sigma hlocal)) p = 0) ∧
    (∀ p ∈ A.xSector,
      (sigma + D.family.coboundary1 i.succ
        (cqCorrectionRG A sigma hlocal)) p = 0) := by
  let f := cqWitnessRG A sigma hlocal
  let correction := cqCorrectionRG A sigma hlocal
  let flow : D.family.Cochain2 i.succ :=
    ∑ q : Q, A.contract.support_decomposition.cqFlow q (f q)
  have hdelta : D.family.coboundary1 i.succ correction =
      rxLocalPart Lq sigma + flow := by
    dsimp [correction, cqCorrectionRG, flow, f]
    calc
      D.family.coboundary1 i.succ
          (∑ q : Q, extendWordLinear (Lq.correctionRegion q)
            (cqWitnessRG A sigma hlocal q)) =
          ∑ q : Q, D.family.coboundary1 i.succ
            (extendWordLinear (Lq.correctionRegion q)
              (cqWitnessRG A sigma hlocal q)) := by rw [map_sum]
      _ = ∑ q : Q,
          (extendWordLinear (Lq.syndromeRegion q)
              (A.contract.rx_local_complexes.cqDelta1 q
                (cqWitnessRG A sigma hlocal q)) +
            A.contract.support_decomposition.cqFlow q
              (cqWitnessRG A sigma hlocal q)) := by
          apply Finset.sum_congr rfl
          intro q hq
          exact A.contract.support_decomposition.cqDelta1_decomposition q
            (cqWitnessRG A sigma hlocal q)
      _ = rxLocalPart Lq sigma + flow := by
          rw [Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro q hq
          rw [(cqWitnessRG_spec A sigma hlocal q).1]
  have hclean : sigma + D.family.coboundary1 i.succ correction =
      rxResidual Lq sigma + flow := by
    calc
      sigma + D.family.coboundary1 i.succ correction =
          sigma + (rxLocalPart Lq sigma + flow) := by rw [hdelta]
      _ = (rxResidual Lq sigma + rxLocalPart Lq sigma) +
            (rxLocalPart Lq sigma + flow) := by
              exact congrArg (fun t => t + (rxLocalPart Lq sigma + flow))
                (RXSupportDecomposition.cq_partition
                  A.contract.support_decomposition sigma)
      _ = rxResidual Lq sigma + flow := by
        have htwo : rxLocalPart Lq sigma + rxLocalPart Lq sigma =
            (0 : D.family.Cochain2 i.succ) := by
          ext j
          exact ZModModule.add_self _
        calc
          (rxResidual Lq sigma + rxLocalPart Lq sigma) +
              (rxLocalPart Lq sigma + flow) =
              rxResidual Lq sigma +
                (rxLocalPart Lq sigma + rxLocalPart Lq sigma) + flow := by
                abel
          _ = rxResidual Lq sigma + 0 + flow := by rw [htwo]
          _ = rxResidual Lq sigma + flow := by simp
  have hflow : HammingWeight flow ≤ HammingWeight (rxLocalPart Lq sigma) := by
    calc
      HammingWeight flow ≤ ∑ q : Q,
          HammingWeight (A.contract.support_decomposition.cqFlow q (f q)) :=
            HammingWeight_univ_sum_le _
      _ ≤ ∑ q : Q, HammingWeight
          (restrictWordLinear (Lq.syndromeRegion q) sigma) := by
            apply Finset.sum_le_sum
            intro q hq
            exact (cqWitnessRG_spec A sigma hlocal q).2
      _ = HammingWeight (rxLocalPart Lq sigma) :=
        (RXSupportDecomposition.cq_local_part_weight
          A.contract.support_decomposition sigma).symm
  have hweight : HammingWeight (sigma + D.family.coboundary1 i.succ correction) ≤
      HammingWeight sigma := by
    calc
      HammingWeight (sigma + D.family.coboundary1 i.succ correction) =
          HammingWeight (rxResidual Lq sigma + flow) := by rw [hclean]
      _ ≤ HammingWeight (rxResidual Lq sigma) + HammingWeight flow :=
        HammingWeight_add_le _ _
      _ ≤ HammingWeight (rxResidual Lq sigma) +
          HammingWeight (rxLocalPart Lq sigma) := Nat.add_le_add_left hflow _
      _ = HammingWeight sigma :=
        RXSupportDecomposition.cq_residual_local_weight
          A.contract.support_decomposition sigma
  refine ⟨hweight, ?_, ?_⟩
  · intro p hp
    rw [hclean]
    have hpreg : p ∈ rxRegionUnion Lq := by
      simpa [A.qSector_eq_regions] using hp
    have hres : rxResidual Lq sigma p = 0 := by
      simp [rxResidual, outsideMaskWord, maskWord, hpreg]
    have hflow' : flow p = 0 := by
      dsimp [flow]
      simp only [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro q hq
      exact A.contract.support_decomposition.cqFlow_outside_q_sector
        q (f q) p (by simpa [A.qSector_eq_regions] using hp)
    change rxResidual Lq sigma p + flow p = 0
    rw [hres, hflow', add_zero]
  · intro p hp
    rw [hclean]
    have hres : rxResidual Lq sigma p = sigma p := by
      simp [rxResidual, outsideMaskWord, maskWord,
        show p ∉ rxRegionUnion Lq by
          intro hpreg
          have hdis := A.sectors_pairwise_disjoint.1
          exact (Finset.disjoint_left.1 hdis
            (by simpa [A.xSector_eq_regions] using hp)
            (by simpa [A.qSector_eq_regions] using hpreg))]
    have hflow' : flow p = 0 := by
      dsimp [flow]
      simp only [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro q hq
      exact A.cqFlow_outside_xSector q (f q) p hp
    change rxResidual Lq sigma p + flow p = 0
    rw [hres, hflow', add_zero, hX p hp]
end QEC.Coding.MultiscaleDecoder.RXCoarseGraining.RXCoarseGrainingData
