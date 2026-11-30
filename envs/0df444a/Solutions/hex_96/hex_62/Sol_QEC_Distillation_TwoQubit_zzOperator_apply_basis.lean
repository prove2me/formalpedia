-- Prove2me | solution 1 for QEC.Distillation.TwoQubit.zzOperator_apply_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:27:55.713804+00:00
-- url     : https://prove2.me/submissions/cebed75c-a873-4463-9f5d-b10eee9cdb74

import Definitions.hex_b9.hex_07.Def_QEC_Distillation_TwoQubitOperations_Clifford
import Definitions.hex_2c.hex_32.Def_QEC_Distillation_TwoQubitOperations_Parity
import Theorems.hex_9e.hex_3a.Thm_QEC_Distillation_TwoQubit_zzOperator_apply
import Theorems.hex_70.hex_52.Thm_QEC_Distillation_TwoQubit_xorTransport_apply_basis
import Theorems.hex_53.hex_b8.Thm_QEC_Distillation_TwoQubit_xorTransport_involutive
import Theorems.hex_d9.hex_ee.Thm_QEC_Distillation_TwoQubit_xorTransport_symm_apply
import Theorems.hex_19.hex_b2.Thm_QEC_Distillation_TwoQubit_xorTransport_tensor_basis
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_apply_basis
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_involutive
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_symm_apply
attribute [local simp] QEC.Distillation.TwoQubit.xorTransport_tensor_basis
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Distillation.TwoQubit.zzOperator_apply

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.TwoQubit
open Semantics Semantics.Qubit
namespace QEC.Distillation.TwoQubit
theorem _root_.solution (bits : Bitstring (Fin 2)) :
    zzOperator
        (EuclideanSpace.basisFun (Bitstring (Fin 2)) Complex bits) =
      (zPhase (bits 0) * zPhase (bits 1)) •
        EuclideanSpace.basisFun (Bitstring (Fin 2)) Complex bits := by
  ext coordinate
  by_cases h : coordinate = bits
  · subst coordinate
    simp [zzOperator_apply]
  · simp [zzOperator_apply, h]
end QEC.Distillation.TwoQubit
