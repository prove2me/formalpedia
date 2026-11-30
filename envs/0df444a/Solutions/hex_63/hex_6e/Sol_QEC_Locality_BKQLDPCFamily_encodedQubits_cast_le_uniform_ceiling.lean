-- Prove2me | solution 1 for QEC.Locality.BKQLDPCFamily.encodedQubits_cast_le_uniform_ceiling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:19:44.986325+00:00
-- url     : https://prove2.me/submissions/98a68f01-6c0b-495c-921a-82f0ddb11792

import Definitions.hex_85.hex_f4.Def_QEC_Locality_ConnectivityTradeoff_QuantitativeRecurrence
import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_c0.hex_71.Def_QEC_Locality_ConnectivityTradeoff_TwoPassDimension
import Theorems.hex_01.hex_3a.Thm_QEC_Locality_BKQLDPCFamily_encodedQubits_cast_le_cMax_coefficient_sq
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_04.hex_cc.Thm_QEC_Locality_BKQLDPCFamily_cMax_lt_one
import Theorems.hex_17.hex_fd.Thm_QEC_Locality_BKQLDPCFamily_cMax_nonneg
import Theorems.hex_c3.hex_64.Thm_QEC_Locality_bkEntropyGap_pos
import Theorems.hex_7d.hex_2c.Thm_QEC_Locality_bkRpowCoefficient_le_entropy_bound
import Theorems.hex_d1.hex_41.Thm_QEC_Locality_bkRpowCoefficient_nonneg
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
attribute [local simp] QEC.Coding.PauliSymplectic.binaryPauliKrausFamily_operator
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



set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
universe u v
open QEC.Locality.BKQLDPCFamily
variable {iota : Nat → Type u} {kappa : Nat → Type v}
variable [∀ n, Fintype (iota n)] [∀ n, DecidableEq (iota n)]
variable [∀ n, Fintype (kappa n)]
namespace QEC.Locality.BKQLDPCFamily
theorem _root_.solution
    (family : BKQLDPCFamily iota kappa) (i : family.Index)
    {ceiling : ℝ} (_hceiling0 : 0 ≤ ceiling) (hceiling1 : ceiling < 1)
    (hcMax : family.cMax i ≤ ceiling) :
    (family.encodedQubits i.1 : ℝ) ≤
      ((3 / (bkEntropyGap * (1 - ceiling))) *
          (3 / (bkEntropyGap * (1 - ceiling)))) * i.1 /
        (((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) *
          ((family.distance i.1 : ℝ) ^ (1 - family.cMax i))) := by
  let coefficient := bkRpowCoefficient 1 (family.cMax i)
  let uniformCoefficient := 3 / (bkEntropyGap * (1 - ceiling))
  have hbase := family.encodedQubits_cast_le_cMax_coefficient_sq i
  have hpointwise := bkRpowCoefficient_le_entropy_bound
    (beta := (1 : ℝ)) (c := family.cMax i) (by norm_num)
      (family.cMax_nonneg i) (family.cMax_lt_one i)
  have hceilingDenominatorPos : 0 < bkEntropyGap * (1 - ceiling) :=
    mul_pos bkEntropyGap_pos (sub_pos.mpr hceiling1)
  have hdenominatorOrder :
      bkEntropyGap * (1 - ceiling) ≤
        bkEntropyGap * (1 - family.cMax i) :=
    mul_le_mul_of_nonneg_left (by linarith) bkEntropyGap_pos.le
  have hcoefficient : coefficient ≤ uniformCoefficient := by
    have hdiv :
        (3 : ℝ) / (bkEntropyGap * (1 - family.cMax i)) ≤
          3 / (bkEntropyGap * (1 - ceiling)) :=
      div_le_div_of_nonneg_left (by norm_num) hceilingDenominatorPos
        hdenominatorOrder
    have hpointwise' : coefficient ≤
        3 / (bkEntropyGap * (1 - family.cMax i)) := by
      simpa [coefficient] using hpointwise
    have hdiv' : 3 / (bkEntropyGap * (1 - family.cMax i)) ≤
        uniformCoefficient := by
      simpa [uniformCoefficient] using hdiv
    exact hpointwise'.trans hdiv'
  have hcoefficientNonneg : 0 ≤ coefficient :=
    bkRpowCoefficient_nonneg (by norm_num) (family.cMax_nonneg i)
      (family.cMax_lt_one i)
  have hsquare : coefficient * coefficient ≤
      uniformCoefficient * uniformCoefficient :=
    mul_self_le_mul_self hcoefficientNonneg hcoefficient
  have hdistancePos : (0 : ℝ) < family.distance i.1 := by
    have hdNat : 0 < family.distance i.1 :=
      Nat.zero_lt_two.trans_le (family.distance_two_le i.1 i.2)
    exact_mod_cast hdNat
  have hdenominatorPos : 0 <
      ((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) *
        ((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) := by
    positivity
  calc
    (family.encodedQubits i.1 : ℝ) ≤
        (coefficient * coefficient) * i.1 /
          (((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) *
            ((family.distance i.1 : ℝ) ^ (1 - family.cMax i))) := by
      simpa [coefficient] using hbase
    _ ≤ (uniformCoefficient * uniformCoefficient) * i.1 /
          (((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) *
            ((family.distance i.1 : ℝ) ^ (1 - family.cMax i))) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hsquare (Nat.cast_nonneg i.1))
        hdenominatorPos.le
    _ = ((3 / (bkEntropyGap * (1 - ceiling))) *
          (3 / (bkEntropyGap * (1 - ceiling)))) * i.1 /
        (((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) *
          ((family.distance i.1 : ℝ) ^ (1 - family.cMax i))) := by
      rfl
end QEC.Locality.BKQLDPCFamily
