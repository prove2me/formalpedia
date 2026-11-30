-- Prove2me | solution 1 for QEC.Coding.BalancedProduct.BE20Unbalanced.dimension_power_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T07:36:14.04043+00:00
-- url     : https://prove2.me/submissions/ef64d24f-27df-43d1-84ce-5e62df4e6930

import Definitions.hex_33.hex_ab.Def_QEC_Coding_BalancedProduct_LPSFamily
import Definitions.hex_25.hex_22.Def_QEC_Coding_BalancedProduct_UnbalancedFamily
import Theorems.hex_33.hex_2c.Thm_QEC_Coding_BalancedProduct_Cyclic_finCyclicEquiv_apply_eq_generator_pow
import Theorems.hex_30.hex_67.Thm_QEC_Coding_BalancedProduct_Cyclic_finCyclicInvEquiv_apply_eq_invGenerator_pow
import Theorems.hex_1d.hex_4c.Thm_QEC_Coding_BalancedProduct_Cyclic_liftedProductData_A
import Theorems.hex_3b.hex_73.Thm_QEC_Coding_BalancedProduct_Cyclic_liftedProductData_B_apply
import Theorems.hex_f1.hex_c5.Thm_QEC_Coding_BalancedProduct_FreeOrbitCoordinates_freeOrbitEquiv_apply
import Theorems.hex_58.hex_76.Thm_QEC_Coding_BalancedProduct_FreeOrbitCoordinates_freeOrbitEquiv_symm_apply
import Theorems.hex_8c.hex_7f.Thm_QEC_Coding_BalancedProduct_FreeOrbitCoordinates_groupAlgebraMatrix_apply
import Theorems.hex_90.hex_b2.Thm_QEC_Coding_BalancedProduct_LPSTanner_checkBlock_basis_same
import Theorems.hex_0d.hex_a6.Thm_QEC_Coding_BalancedProduct_LPSTanner_incidentAsEdge_edgeAsIncident
import Theorems.hex_55.hex_ff.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_dualData_A
import Theorems.hex_40.hex_31.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_dualData_B
import Theorems.hex_50.hex_9e.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_dualData_dualData
import Theorems.hex_f7.hex_bf.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_swapWord_inl_apply
import Theorems.hex_ce.hex_4e.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_swapWord_inr_apply
import Theorems.hex_7a.hex_45.Thm_QEC_Coding_BalancedProduct_LiftedProductDuality_swapWord_swapWord
import Theorems.hex_0e.hex_3a.Thm_QEC_Coding_BalancedProduct_PKDistance_horizontalPart_apply
import Theorems.hex_06.hex_5a.Thm_QEC_Coding_BalancedProduct_PKDistance_verticalPart_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_19.hex_ca.Thm_QEC_Coding_ClassicalWeightReduction_originalBoundary_single
import Theorems.hex_d1.hex_b8.Thm_QEC_Coding_FiberBundle_RandomBase_columnDistribution_apply
import Theorems.hex_fe.hex_13.Thm_QEC_Coding_FiberBundle_RandomBase_distribution_apply
import Theorems.hex_47.hex_32.Thm_QEC_Coding_FiberBundle_RandomBase_groupedDistribution_apply
import Theorems.hex_1f.hex_2c.Thm_QEC_Coding_FiberBundle_RandomBase_independentProduct_apply
import Theorems.hex_9f.hex_97.Thm_QEC_Coding_FiberBundle_RandomTwist_distribution_apply
import Theorems.hex_a1.hex_94.Thm_QEC_Coding_FiberBundle_TwistGraph_blockEquiv_apply
import Theorems.hex_50.hex_08.Thm_QEC_Coding_FiberBundle_TwistGraph_inNeighbor_eq_sub
import Theorems.hex_f9.hex_2d.Thm_QEC_Coding_FiberBundle_TwistGraph_inNeighbor_outNeighbor
import Theorems.hex_df.hex_7c.Thm_QEC_Coding_FiberBundle_TwistGraph_outNeighbor_eq_add
import Theorems.hex_2b.hex_38.Thm_QEC_Coding_FiberBundle_TwistGraph_outNeighbor_inNeighbor
import Theorems.hex_85.hex_d6.Thm_QEC_Coding_FiberBundle_homologyBaseProjection_add
import Theorems.hex_74.hex_4c.Thm_QEC_Coding_FiberBundle_mem_horizontalBoundaryShadow_iff
import Theorems.hex_4a.hex_34.Thm_QEC_Coding_FiberBundle_multipleRotation_val
import Theorems.hex_20.hex_45.Thm_QEC_Coding_FiberBundle_translateBundleWord_apply_inl
import Theorems.hex_f6.hex_82.Thm_QEC_Coding_FiberBundle_translateBundleWord_apply_inr
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_82.hex_3d.Thm_QEC_Coding_LiftedProduct_firstRestriction_firstZeroExtension
import Theorems.hex_16.hex_2b.Thm_QEC_Coding_LiftedProduct_firstRestriction_secondZeroExtension
import Theorems.hex_7a.hex_aa.Thm_QEC_Coding_LiftedProduct_secondRestriction_firstZeroExtension
import Theorems.hex_08.hex_e4.Thm_QEC_Coding_LiftedProduct_secondRestriction_secondZeroExtension
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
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
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.BalancedProduct.Cyclic.finCyclicEquiv_apply_eq_generator_pow
attribute [local simp] QEC.Coding.BalancedProduct.Cyclic.finCyclicInvEquiv_apply_eq_invGenerator_pow
attribute [local simp] QEC.Coding.BalancedProduct.Cyclic.liftedProductData_A
attribute [local simp] QEC.Coding.BalancedProduct.Cyclic.liftedProductData_B_apply
attribute [local simp] QEC.Coding.BalancedProduct.FreeOrbitCoordinates.freeOrbitEquiv_apply
attribute [local simp] QEC.Coding.BalancedProduct.FreeOrbitCoordinates.freeOrbitEquiv_symm_apply
attribute [local simp] QEC.Coding.BalancedProduct.FreeOrbitCoordinates.groupAlgebraMatrix_apply
attribute [local simp] QEC.Coding.BalancedProduct.LPSTanner.checkBlock_basis_same
attribute [local simp] QEC.Coding.BalancedProduct.LPSTanner.incidentAsEdge_edgeAsIncident
attribute [local simp] QEC.Coding.BalancedProduct.LiftedProductDuality.dualData_A
attribute [local simp] QEC.Coding.BalancedProduct.LiftedProductDuality.dualData_B
attribute [local simp] QEC.Coding.BalancedProduct.LiftedProductDuality.dualData_dualData
attribute [local simp] QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inl_apply
attribute [local simp] QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_inr_apply
attribute [local simp] QEC.Coding.BalancedProduct.LiftedProductDuality.swapWord_swapWord
attribute [local simp] QEC.Coding.BalancedProduct.PKDistance.horizontalPart_apply
attribute [local simp] QEC.Coding.BalancedProduct.PKDistance.verticalPart_apply
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single
attribute [local simp] QEC.Coding.ClassicalWeightReduction.originalBoundary_single
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.columnDistribution_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.distribution_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.groupedDistribution_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomBase.independentProduct_apply
attribute [local simp] QEC.Coding.FiberBundle.RandomTwist.distribution_apply
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.blockEquiv_apply
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.inNeighbor_eq_sub
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.inNeighbor_outNeighbor
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.outNeighbor_eq_add
attribute [local simp] QEC.Coding.FiberBundle.TwistGraph.outNeighbor_inNeighbor
attribute [local simp] QEC.Coding.FiberBundle.homologyBaseProjection_add
attribute [local simp] QEC.Coding.FiberBundle.mem_horizontalBoundaryShadow_iff
attribute [local simp] QEC.Coding.FiberBundle.multipleRotation_val
attribute [local simp] QEC.Coding.FiberBundle.translateBundleWord_apply_inl
attribute [local simp] QEC.Coding.FiberBundle.translateBundleWord_apply_inr
attribute [local simp] QEC.Coding.FiniteSymplectic.form_apply
attribute [local simp] QEC.Coding.LiftedProduct.firstRestriction_firstZeroExtension
attribute [local simp] QEC.Coding.LiftedProduct.firstRestriction_secondZeroExtension
attribute [local simp] QEC.Coding.LiftedProduct.secondRestriction_firstZeroExtension
attribute [local simp] QEC.Coding.LiftedProduct.secondRestriction_secondZeroExtension
attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2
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
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.BE20Unbalanced
open QEC.Coding
open LPSFamily LPSGraph LPSQuotientTanner
namespace QEC.Coding.BalancedProduct.BE20Unbalanced
theorem _root_.solution
    (q N K : Nat)
    (hqLarge : familyThreshold ≤ q)
    (hN : N = 401 * q * (q ^ 2 - 1))
    (hKLower : q ^ 2 - 1 ≤ K)
    (hKUpper : K ≤ 201 * (q ^ 2 - 1)) :
    N ^ 2 ≤ dimensionLowerCoefficient * K ^ 3 ∧
      K ^ 3 ≤ dimensionUpperCoefficient * N ^ 2 := by
  dsimp [familyThreshold] at hqLarge
  have hqSqGe : 2 ≤ q ^ 2 := by nlinarith
  have hqSqPos : 1 ≤ q ^ 2 - 1 := by
    omega
  have hKPos : 1 ≤ K := hqSqPos.trans hKLower
  have hqSqLe : q ^ 2 ≤ 2 * K := by
    calc
      q ^ 2 = (q ^ 2 - 1) + 1 := by omega
      _ ≤ K + K := Nat.add_le_add hKLower hKPos
      _ = 2 * K := by ring
  have hNUpper : N ≤ 401 * q ^ 3 := by
    rw [hN]
    have hsub : q ^ 2 - 1 ≤ q ^ 2 := Nat.sub_le _ _
    calc
      401 * q * (q ^ 2 - 1) ≤ 401 * q * q ^ 2 :=
        Nat.mul_le_mul_left (401 * q) hsub
      _ = 401 * q ^ 3 := by ring
  constructor
  · calc
      N ^ 2 ≤ (401 * q ^ 3) ^ 2 := pow_le_pow_left' hNUpper 2
      _ = 401 ^ 2 * (q ^ 2) ^ 3 := by ring
      _ ≤ 401 ^ 2 * (2 * K) ^ 3 := by gcongr
      _ = dimensionLowerCoefficient * K ^ 3 := by
        simp only [dimensionLowerCoefficient]
        ring
  · have hSubLe : q ^ 2 ≤ 2 * (q ^ 2 - 1) := by
      calc
        q ^ 2 = (q ^ 2 - 1) + 1 := by omega
        _ ≤ (q ^ 2 - 1) + (q ^ 2 - 1) :=
          Nat.add_le_add_left hqSqPos _
        _ = 2 * (q ^ 2 - 1) := by ring
    have hCube : (q ^ 2) ^ 3 ≤
        4 * (q ^ 2 * (q ^ 2 - 1) ^ 2) := by
      calc
        (q ^ 2) ^ 3 = q ^ 2 * (q ^ 2) ^ 2 := by ring
        _ ≤ q ^ 2 * (2 * (q ^ 2 - 1)) ^ 2 := by gcongr
        _ = 4 * (q ^ 2 * (q ^ 2 - 1) ^ 2) := by ring
    have hBaseToN : q ^ 2 * (q ^ 2 - 1) ^ 2 ≤ N ^ 2 := by
      rw [hN]
      calc
        q ^ 2 * (q ^ 2 - 1) ^ 2 ≤
            401 ^ 2 * (q ^ 2 * (q ^ 2 - 1) ^ 2) := by
          simpa only [one_mul] using Nat.mul_le_mul_right
            (q ^ 2 * (q ^ 2 - 1) ^ 2) (by norm_num : 1 ≤ 401 ^ 2)
        _ = (401 * q * (q ^ 2 - 1)) ^ 2 := by ring
    calc
      K ^ 3 ≤ (201 * (q ^ 2 - 1)) ^ 3 :=
        pow_le_pow_left' hKUpper 3
      _ ≤ 201 ^ 3 * (q ^ 2) ^ 3 := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _
          (pow_le_pow_left' (Nat.sub_le (q ^ 2) 1) 3)
      _ ≤ 201 ^ 3 *
          (4 * (q ^ 2 * (q ^ 2 - 1) ^ 2)) :=
        Nat.mul_le_mul_left _ hCube
      _ ≤ 4 * 201 ^ 3 * N ^ 2 := by
        nlinarith [Nat.mul_le_mul_left (4 * 201 ^ 3) hBaseToN]
      _ = dimensionUpperCoefficient * N ^ 2 := by
        simp [dimensionUpperCoefficient]
end QEC.Coding.BalancedProduct.BE20Unbalanced
