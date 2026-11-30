-- Prove2me | solution 1 for QEC.Distillation.BK05T.tInputSquaredOverlap_eq_bloch_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T14:30:24.334758+00:00
-- url     : https://prove2.me/submissions/677cbe26-4133-4255-aaba-149993b17693

import Definitions.hex_bd.hex_46.Def_QEC_Distillation_Universality_OneQubitMagic
import Definitions.hex_c5.hex_f2.Def_QEC_Distillation_Core_TransversalGate
import Definitions.hex_a0.hex_af.Def_QEC_Semantics_Entropy_Convexity
import Definitions.hex_65.hex_e7.Def_QEC_Semantics_Instruments_Core
import Definitions.hex_15.hex_75.Def_QEC_Distillation_FiveQubitT_Input
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_0d.hex_ec.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_apply
import Theorems.hex_11.hex_36.Thm_QEC_Distillation_OneQubitMagic_phaseShiftLinearEquiv_symm_apply
import Theorems.hex_c6.hex_d9.Thm_QEC_Distillation_OneQubitMagic_phaseShiftTransport_apply
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_c6.hex_44.Thm_QEC_Distillation_OneQubitMagic_trace_pauli_mul_blochProjector
import Theorems.hex_fc.hex_90.Thm_QEC_Semantics_DensityOperator_convexCombination_toOperator
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_11.hex_44.Thm_QEC_Semantics_Qubit_pauliX_trace
import Theorems.hex_6d.hex_ba.Thm_QEC_Semantics_Qubit_pauliY_trace
import Theorems.hex_fb.hex_c6.Thm_QEC_Semantics_Qubit_pauliZ_trace
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftLinearEquiv_symm_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phaseShiftTransport_apply
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Semantics.DensityOperator.convexCombination_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.BK05T
open Semantics Semantics.Qubit
open OneQubitMagic
open scoped BigOperators
namespace QEC.Distillation.BK05T
theorem _root_.solution
    (rho : DensityOperator QubitSpace) (r : PauliAxis → Real)
    (hrho : rho.toOperator = blochProjector r) :
    tInputSquaredOverlap rho =
      (1 + (r .x + r .y + r .z) / Real.sqrt 3) / 2 := by
  unfold tInputSquaredOverlap projectionSquaredOverlap
  rw [hrho]
  have hprojector : tProjector tZeroDirection =
      (2 : Complex)⁻¹ • (1 + (Real.sqrt 3 : Complex)⁻¹ •
        (pauliX + pauliY + pauliZ)) := by
    simp [tProjector, tZeroDirection, tReference, tBlochOfDirection,
      signedCoordinateValue, blochProjector, blochOperator]
  have htrace : LinearMap.trace Complex QubitSpace (blochProjector r) = 1 := by
    simp [blochProjector, blochOperator, pauliX_trace, pauliY_trace,
      pauliZ_trace]
  have htx : LinearMap.trace Complex QubitSpace (pauliX * blochProjector r) = r .x := by
    simpa [pauliOperator] using trace_pauli_mul_blochProjector r .x
  have hty : LinearMap.trace Complex QubitSpace (pauliY * blochProjector r) = r .y := by
    simpa [pauliOperator] using trace_pauli_mul_blochProjector r .y
  have htz : LinearMap.trace Complex QubitSpace (pauliZ * blochProjector r) = r .z := by
    simpa [pauliOperator] using trace_pauli_mul_blochProjector r .z
  rw [hprojector]
  simp only [smul_mul_assoc, add_mul, one_mul, map_smul, map_add, htrace]
  rw [htx, hty, htz]
  have hsqrt : Real.sqrt (3 : Real) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have hsqrtSq : Real.sqrt (3 : Real) ^ 2 = 3 :=
    Real.sq_sqrt (by norm_num)
  norm_num
  field_simp [hsqrt]
  ring_nf
  rw [hsqrtSq]
  ring
end QEC.Distillation.BK05T
