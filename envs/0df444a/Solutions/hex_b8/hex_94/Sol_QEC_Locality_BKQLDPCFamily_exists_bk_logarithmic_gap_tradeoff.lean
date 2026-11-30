-- Prove2me | solution 1 for QEC.Locality.BKQLDPCFamily.exists_bk_logarithmic_gap_tradeoff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T14:31:05.630892+00:00
-- url     : https://prove2.me/submissions/68559c4c-5ce4-44fe-81e5-6881e046058d

import Definitions.hex_c0.hex_71.Def_QEC_Locality_ConnectivityTradeoff_TwoPassDimension
import Definitions.hex_07.hex_d0.Def_QEC_Results_LocalityBounds_ConnectivitySeparator
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_1b.hex_82.Thm_QEC_Coding_FiniteSymplectic_form_apply
import Theorems.hex_1c.hex_8f.Thm_QEC_Coding_PauliSymplectic_binaryPauliKrausFamily_operator
import Theorems.hex_f1.hex_6a.Thm_QEC_Locality_BKQLDPCFamily_eventually_encodedQubits_cast_le_cMax_logarithmic_gap_bound
import Theorems.hex_c3.hex_64.Thm_QEC_Locality_bkEntropyGap_pos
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


section
noncomputable section
namespace QEC.Locality
universe u v
namespace BKQLDPCFamily
variable {iota : Nat → Type u} {kappa : Nat → Type v}
variable [∀ n, Fintype (iota n)] [∀ n, DecidableEq (iota n)]
variable [∀ n, Fintype (kappa n)]
private theorem two_pass_denominator_inv_eq_public_rpow
    {d c : ℝ} (hd : 0 < d) :
    (d ^ (1 - c) * d ^ (1 - c))⁻¹ = d ^ (2 * (c - 1)) := by
  rw [← Real.rpow_add hd]
  rw [show 2 * (c - 1) = -((1 - c) + (1 - c)) by ring, Real.rpow_neg hd.le]
private theorem two_pass_logarithmic_gap_bound_public_shape
    {k n d c gamma : ℝ} (hd : 0 < d)
    (hbound : k ≤
      ((3 * Real.log n / (bkEntropyGap * gamma)) *
          (3 * Real.log n / (bkEntropyGap * gamma))) * n /
        ((d ^ (1 - c)) * (d ^ (1 - c))) ) :
    k ≤ ((3 / (bkEntropyGap * gamma)) * (3 / (bkEntropyGap * gamma))) * n *
      d ^ (2 * (c - 1)) * (Real.log n) ^ 2 := by
  calc
    k ≤ ((3 * Real.log n / (bkEntropyGap * gamma)) *
          (3 * Real.log n / (bkEntropyGap * gamma))) * n /
        ((d ^ (1 - c)) * (d ^ (1 - c))) := hbound
    _ = ((3 / (bkEntropyGap * gamma)) * (3 / (bkEntropyGap * gamma))) * n *
        d ^ (2 * (c - 1)) * (Real.log n) ^ 2 := by
      rw [div_eq_mul_inv, two_pass_denominator_inv_eq_public_rpow hd]
      ring
end BKQLDPCFamily
end QEC.Locality
end
end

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
    (family : BKQLDPCFamily iota kappa) (hcofinal : family.HasCofinalValidIndices)
    {gamma : ℝ} (hgamma : 0 < gamma)
    (hgap : family.EventuallyOnValidIndices (fun i ↦
      gamma ≤ (1 - family.cMax i) * Real.log i.1)) :
    ∃ K : ℝ, 0 < K ∧ family.EventuallyOnValidIndices (fun i ↦
      (family.encodedQubits i.1 : ℝ) ≤ K * i.1 *
        (family.distance i.1 : ℝ) ^ (2 * (family.cMax i - 1)) *
          (Real.log i.1) ^ 2) := by
  rcases hcofinal 0 with ⟨_, _, _⟩
  let K : ℝ := (3 / (bkEntropyGap * gamma)) * (3 / (bkEntropyGap * gamma))
  have hdenomPos : 0 < bkEntropyGap * gamma :=
    mul_pos bkEntropyGap_pos hgamma
  have hKPos : 0 < K := by
    dsimp [K]
    exact mul_pos (div_pos (by norm_num) hdenomPos) (div_pos (by norm_num) hdenomPos)
  rcases family.eventually_encodedQubits_cast_le_cMax_logarithmic_gap_bound
      hgamma hgap with ⟨start, hstart⟩
  refine ⟨K, hKPos, start, ?_⟩
  intro n hn hvalid
  have hdistance : (0 : ℝ) < family.distance n := by
    exact_mod_cast Nat.zero_lt_two.trans_le (family.distance_two_le n hvalid)
  simpa [K] using two_pass_logarithmic_gap_bound_public_shape hdistance
    (hstart n hn hvalid)
end QEC.Locality.BKQLDPCFamily
