-- Prove2me | solution 1 for QEC.Semantics.Qubit.localXSupport_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:43:44.347537+00:00
-- url     : https://prove2.me/submissions/a0504ea8-3ac2-4445-91fa-dfcd7d9ea0b8

import Definitions.hex_6d.hex_0b.Def_QEC_Semantics_Core_Definitions
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Theorems.hex_42.hex_c0.Thm_QEC_Semantics_Qubit_flipSupport_singleton
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open QEC.Semantics.Qubit
open Classical
open scoped BigOperators ComplexOrder
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace QEC.Semantics.Qubit
theorem _root_.solution (i : ι) :
    localXSupport ({i} : Finset ι) = localX i := by
  ext ψ bits
  simp [flipSupport_singleton]
end QEC.Semantics.Qubit
