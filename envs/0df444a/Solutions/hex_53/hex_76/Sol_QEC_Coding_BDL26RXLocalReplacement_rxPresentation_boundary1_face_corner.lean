-- Prove2me | solution 1 for QEC.Coding.BDL26RXLocalReplacement.rxPresentation_boundary1_face_corner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T01:07:20.899952+00:00
-- url     : https://prove2.me/submissions/3aed174a-0baf-490a-a8f5-ae2b6718d28b

import Definitions.hex_ad.hex_a3.Def_QEC_Coding_FiniteAlternatingConstruction_RXLocalReplacement
import Definitions.hex_89.hex_19.Def_QEC_Coding_FiniteAlternatingConstruction_RZCoordinateBridge
import Definitions.hex_16.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_RXPresentationCochain
import Theorems.hex_e5.hex_66.Thm_QEC_Coding_BDL26FiniteAlternatingCore_alternatingCarrier_zero
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_source_val
import Theorems.hex_11.hex_36.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRx_target_val
import Theorems.hex_46.hex_0c.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_source_val
import Theorems.hex_ce.hex_63.Thm_QEC_Coding_BDL26FiniteAlternatingCore_finiteRz_target_val
import Theorems.hex_98.hex_91.Thm_QEC_Coding_BDL26FiniteTannerSquare_doubleCylinderEndInclusion_apply
import Theorems.hex_8e.hex_d6.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzFace_card
import Theorems.hex_80.hex_88.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzQ_card
import Theorems.hex_59.hex_75.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzX_card
import Theorems.hex_51.hex_18.Thm_QEC_Coding_BDL26RZLocalReplacement_baseScaleFive_rzZ_card
import Theorems.hex_f3.hex_8f.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_map2Coord_canonicalBasis
import Theorems.hex_63.hex_2a.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary0_canonicalBasis_apply
import Theorems.hex_14.hex_b2.Thm_QEC_Coding_BDL26RZMap1CoordinateBridge_tannerCoboundary1_canonicalBasis_apply
import Theorems.hex_04.hex_bd.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderEdge_card
import Theorems.hex_53.hex_62.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0DoubleCylinderVertex_card
import Theorems.hex_64.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarEdge_card
import Theorems.hex_42.hex_69.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0StarVertex_card
import Theorems.hex_3c.hex_79.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionEdge_card
import Theorems.hex_82.hex_ec.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ0SubdivisionVertex_card
import Theorems.hex_81.hex_58.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderEdge_card
import Theorems.hex_24.hex_3c.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4DoubleCylinderVertex_card
import Theorems.hex_e7.hex_d3.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarEdge_card
import Theorems.hex_e5.hex_44.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4StarVertex_card
import Theorems.hex_78.hex_3a.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionEdge_card
import Theorems.hex_43.hex_cb.Thm_QEC_Coding_BDL26TannerLocalRegularity_baseQ4SubdivisionVertex_card
import Theorems.hex_c9.hex_c0.Thm_QEC_Coding_BDL26TannerLocalRegularity_qDoubleCylinderEndRestriction_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_19.hex_ca.Thm_QEC_Coding_ClassicalWeightReduction_originalBoundary_single
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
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
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_17.hex_ec.Thm_QEC_Locality_BGKLSeparatorTree_IsNode_trans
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
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.alternatingCarrier_zero
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRx_target_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_source_val
attribute [local simp] QEC.Coding.BDL26FiniteAlternatingCore.finiteRz_target_val
attribute [local simp] QEC.Coding.BDL26FiniteTannerSquare.doubleCylinderEndInclusion_apply
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzFace_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzQ_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzX_card
attribute [local simp] QEC.Coding.BDL26RZLocalReplacement.baseScaleFive_rzZ_card
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.map2Coord_canonicalBasis
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary0_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26RZMap1CoordinateBridge.tannerCoboundary1_canonicalBasis_apply
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ0SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4DoubleCylinderVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4StarVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionEdge_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.baseQ4SubdivisionVertex_card
attribute [local simp] QEC.Coding.BDL26TannerLocalRegularity.qDoubleCylinderEndRestriction_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.originalBoundary_single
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
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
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
namespace QEC.Coding.BDL26RXLocalReplacement
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RZMap1CoordinateBridge (tannerCoboundary0 tannerCoboundary1)
open scoped BigOperators
private theorem rxPresentationCochain_qDoubleCylinderVertexXIncidence_atRoot
    (P : TannerSquarePresentation) (S : OddScale)
    (x : P.X) (q : P.Q) (hxq : P.xq x q = true)
    (root : QStarEdge P q) (qVertex : QDoubleCylinderVertex P q S)
    (xVertex : DoubleCylinderVertex P x S) :
    qDoubleCylinderVertexXIncidence P q x S xVertex qVertex =
      rxPresentationCochainVertexIndicator xVertex
        (qToXDoubleCylinderVertexAtRoot P q x hxq S root qVertex) := by
  classical
  rcases xVertex with ⟨xCopy, xVertex⟩
  rcases qVertex with ⟨qCopy, qVertex⟩
  fin_cases xCopy <;> fin_cases qCopy
  all_goals
    rcases xVertex with oldVertex | edgeInterior | faceInterior
  all_goals
    rcases qVertex with oldVertex' | edgeInterior'
  all_goals
    first
    | (rcases oldVertex' with cone | endpoint <;>
        simp [qDoubleCylinderVertexXIncidence, qSubdivisionVertexXIncidence,
          qToXDoubleCylinderVertexAtRoot, qToXSubdivisionVertexAtRoot,
          qToXBoundaryVertexAtRoot, xStarBoundaryVertexToStar,
          xBoundaryEdgeStart, xBoundaryEdgeEnd, qToXBoundaryEdge,
          rxPresentationCochainVertexIndicator, Subtype.ext_iff, Prod.ext_iff, hxq])
    | simp [qDoubleCylinderVertexXIncidence, qSubdivisionVertexXIncidence,
        qToXDoubleCylinderVertexAtRoot, qToXSubdivisionVertexAtRoot,
        qToXBoundaryVertexAtRoot, xStarBoundaryVertexToStar,
        xBoundaryEdgeStart, xBoundaryEdgeEnd, qToXBoundaryEdge,
        rxPresentationCochainVertexIndicator, Subtype.ext_iff, Prod.ext_iff, hxq]
  all_goals
    rcases edgeInterior with ⟨⟨edge, hmem⟩, index⟩
    rcases edge with xqEdge | qzEdge
    · simp [xStarBoundaryEdgeToStar, rxPresentationCochainVertexIndicator,
        Subtype.ext_iff] at hmem ⊢
    · simp [xStarBoundaryEdgeToStar, qToXBoundaryEdge,
        rxPresentationCochainVertexIndicator, Subtype.ext_iff, Prod.ext_iff, and_assoc]
private theorem rxPresentationCochain_qDoubleCylinderVertexXIncidence_endpoint
    (P : TannerSquarePresentation) (S : OddScale)
    (x : P.X) (q : P.Q) (hxq : P.xq x q = true)
    (qEdge : QDoubleCylinderEdge P q S) (endpoint : Two)
    (xVertex : DoubleCylinderVertex P x S) :
    qDoubleCylinderVertexXIncidence P q x S xVertex
        (edgeEndpoint (qDoubleCylinderEdgeStart P q S)
          (qDoubleCylinderEdgeEnd P q S) qEdge endpoint) =
      rxPresentationCochainVertexIndicator xVertex
        (edgeEndpoint (tannerDoubleCylinderEdgeStart P x S)
          (tannerDoubleCylinderEdgeEnd P x S)
          (qToXDoubleCylinderEdgeRaw P q x hxq S qEdge) endpoint) := by
  let root := qDoubleCylinderUnderlyingStarEdge P q S qEdge
  refine rxPresentationCochainFinTwoElim (motive := fun endpoint =>
    qDoubleCylinderVertexXIncidence P q x S xVertex
        (edgeEndpoint (qDoubleCylinderEdgeStart P q S)
          (qDoubleCylinderEdgeEnd P q S) qEdge endpoint) =
      rxPresentationCochainVertexIndicator xVertex
        (edgeEndpoint (tannerDoubleCylinderEdgeStart P x S)
          (tannerDoubleCylinderEdgeEnd P x S)
          (qToXDoubleCylinderEdgeRaw P q x hxq S qEdge) endpoint)) ?_ ?_ endpoint
  · simp only [edgeEndpoint, twoSelect_zero]
    rw [rxPresentationCochain_qDoubleCylinderVertexXIncidence_atRoot P S x q hxq root]
    rw [qToXDoubleCylinderEdgeRaw_start P q x hxq S root qEdge]
  · simp only [edgeEndpoint, twoSelect_one]
    rw [rxPresentationCochain_qDoubleCylinderVertexXIncidence_atRoot P S x q hxq root]
    rw [qToXDoubleCylinderEdgeRaw_end P q x hxq S root qEdge]
private theorem rxPresentationCochain_doubleCylinderEdgeVertexMatrix_eq_endpointIndicators
    (P : TannerSquarePresentation) (S : OddScale) (x : P.X)
    (vertex : DoubleCylinderVertex P x S)
    (edge : DoubleCylinderEdge P x S) :
    doubleCylinderEdgeVertexMatrix P x S vertex edge =
      rxPresentationCochainVertexIndicator vertex (tannerDoubleCylinderEdgeStart P x S edge) +
        rxPresentationCochainVertexIndicator vertex (tannerDoubleCylinderEdgeEnd P x S edge) := by
  classical
  rcases edge with ⟨copy, subdivisionEdge⟩ | boundaryVertex
  · rcases vertex with ⟨vertexCopy, vertexValue⟩
    fin_cases vertexCopy <;> fin_cases copy <;>
      simp [doubleCylinderEdgeVertexMatrix, subdivisionEdgeVertexMatrix,
        tannerDoubleCylinderEdgeStart, tannerDoubleCylinderEdgeEnd,
        rxPresentationCochainVertexIndicator]
  · rcases vertex with ⟨vertexCopy, vertexValue⟩
    fin_cases vertexCopy <;>
      simp [doubleCylinderEdgeVertexMatrix, tannerDoubleCylinderEdgeStart,
        tannerDoubleCylinderEdgeEnd, rxPresentationCochainVertexIndicator]
private theorem rxMatrix_localEdge_eq_one_iff
    (P : TannerSquarePresentation) (S : OddScale) (x : P.X)
    (v : DoubleCylinderVertex P x S) (e : DoubleCylinderEdge P x S) :
    doubleCylinderEdgeVertexMatrix P x S v e = 1 ↔
      v = tannerDoubleCylinderEdgeStart P x S e ∨
      v = tannerDoubleCylinderEdgeEnd P x S e := by
  classical
  rw [rxPresentationCochain_doubleCylinderEdgeVertexMatrix_eq_endpointIndicators]
  have hne := tannerDoubleCylinderEdgeStart_ne_end P x S e
  by_cases ha : v = tannerDoubleCylinderEdgeStart P x S e
  · have hb : v ≠ tannerDoubleCylinderEdgeEnd P x S e := by
      intro hb
      exact hne (ha.symm.trans hb)
    simp [rxPresentationCochainVertexIndicator, ha, hb, hne, Ne.symm hne]
  · by_cases hb : v = tannerDoubleCylinderEdgeEnd P x S e <;>
      simp [rxPresentationCochainVertexIndicator, ha, hb, hne, Ne.symm hne]
end QEC.Coding.BDL26RXLocalReplacement
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RXLocalReplacement
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RZMap1CoordinateBridge (tannerCoboundary0 tannerCoboundary1)
open scoped BigOperators
namespace QEC.Coding.BDL26RXLocalReplacement
theorem _root_.solution
    (P : TannerSquarePresentation) (S : OddScale)
    (face : RXFace P S) (corner : Two) :
    rxBoundary1Matrix P S (rxFaceX P S face)
      (rxFaceQ P S face corner) = 1 := by
  rcases face with localFace | glue | old
  · rcases localFace with ⟨x, cell, material⟩
    fin_cases corner
    · obtain ⟨endpoint, he⟩ := localFaceX_eq_q0_endpoint P x S cell material
      change rxBoundary1Matrix P S (localFaceX P S ⟨x, cell, material⟩)
        (Sum.inl ⟨x, localFaceQ0EdgeAt P x S cell material⟩) = 1
      rw [he]
      simp only [rxBoundary1Matrix, dite_true]
      apply (rxMatrix_localEdge_eq_one_iff P S x _ _).2
      fin_cases endpoint
      · exact Or.inl rfl
      · exact Or.inr rfl
    · obtain ⟨endpoint, he⟩ := localFaceX_eq_q1_endpoint P x S cell material
      change rxBoundary1Matrix P S (localFaceX P S ⟨x, cell, material⟩)
        (Sum.inl ⟨x, localFaceQ1EdgeAt P x S cell material⟩) = 1
      rw [he]
      simp only [rxBoundary1Matrix, dite_true]
      apply (rxMatrix_localEdge_eq_one_iff P S x _ _).2
      fin_cases endpoint
      · exact Or.inl rfl
      · exact Or.inr rfl
  · rcases glue with ⟨a, edge, endpoint⟩
    fin_cases corner
    · change rxBoundary1Matrix P S
        ⟨a.1.1, edgeEndpoint (tannerDoubleCylinderEdgeStart P a.1.1 S)
          (tannerDoubleCylinderEdgeEnd P a.1.1 S)
          (qToXDoubleCylinderEdgeRaw P a.1.2 a.1.1 a.2 S edge) endpoint⟩
        (Sum.inl ⟨a.1.1, qToXDoubleCylinderEdgeRaw P a.1.2 a.1.1 a.2 S edge⟩) = 1
      simp only [rxBoundary1Matrix, dite_true]
      apply (rxMatrix_localEdge_eq_one_iff P S _ _ _).2
      fin_cases endpoint
      · exact Or.inl rfl
      · exact Or.inr rfl
    · change qDoubleCylinderVertexXIncidence P a.1.2 a.1.1 S
        (edgeEndpoint (tannerDoubleCylinderEdgeStart P a.1.1 S)
          (tannerDoubleCylinderEdgeEnd P a.1.1 S)
          (qToXDoubleCylinderEdgeRaw P a.1.2 a.1.1 a.2 S edge) endpoint)
        (edgeEndpoint (qDoubleCylinderEdgeStart P a.1.2 S)
          (qDoubleCylinderEdgeEnd P a.1.2 S) edge endpoint) = 1
      rw [rxPresentationCochain_qDoubleCylinderVertexXIncidence_endpoint P S _ _ a.2]
      simp [rxPresentationCochainVertexIndicator]
  · rcases old with ⟨face, copy⟩
    change qDoubleCylinderVertexXIncidence P (P.faceQ face corner)
      (P.faceX face) S
      (copy, Sum.inl (xStarFaceZVertex P (P.faceX face) (oldFaceInXStar P face)))
      (copy, Sum.inl (Sum.inr
        (⟨P.faceZ face, P.data.faceQ_qz face corner⟩ :
          QStarEdge P (P.faceQ face corner)))) = 1
    rw [rxPresentationCochain_qDoubleCylinderVertexXIncidence_atRoot P S _ _
      (P.data.faceQ_xq face corner)
      (⟨P.faceZ face, P.data.faceQ_qz face corner⟩ :
        QStarEdge P (P.faceQ face corner))]
    rw [qToXDoubleCylinderVertexAtRoot_oldZFace]
    simp [rxPresentationCochainVertexIndicator]
end QEC.Coding.BDL26RXLocalReplacement
