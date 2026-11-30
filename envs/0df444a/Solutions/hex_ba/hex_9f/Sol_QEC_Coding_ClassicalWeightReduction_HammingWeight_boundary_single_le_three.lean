-- Prove2me | solution 1 for QEC.Coding.ClassicalWeightReduction.HammingWeight_boundary_single_le_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T21:50:22.842599+00:00
-- url     : https://prove2.me/submissions/ced83338-284a-4e29-bef8-66df7eb82ea7

import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_3e.hex_1c.Def_QEC_Coding_CodeReduction_Classical_Core
import Theorems.hex_b8.hex_6c.Thm_QEC_Coding_ClassicalWeightReduction_boundary_single
import Theorems.hex_20.hex_f4.Thm_QEC_Coding_ClassicalWeightReduction_HammingWeight_primaryBitBoundary_le_three
import Theorems.hex_e6.hex_eb.Thm_QEC_Coding_ClassicalWeightReduction_HammingWeight_auxiliaryBitBoundary_le_two
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Coding.ClassicalWeightReduction.boundary_single

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ClassicalWeightReduction
open scoped BigOperators
universe u v w
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
variable {Check : Type v} {Bit : Type w}
variable [Fintype Check] [DecidableEq Check]
variable [Fintype Bit] [DecidableEq Bit]
variable (R : Check → Bit → Prop) [DecidableRel R]
omit [Fintype F]
namespace QEC.Coding.ClassicalWeightReduction
theorem _root_.solution (i : WeightReducedBit R) :
    HammingWeight (boundary (F := F) R (Pi.single i 1)) ≤ 3 := by
  rw [boundary_single]
  cases i with
  | inl e => exact HammingWeight_primaryBitBoundary_le_three (F := F) R e
  | inr a =>
      exact (HammingWeight_auxiliaryBitBoundary_le_two (F := F) R a).trans
        (by norm_num)
end QEC.Coding.ClassicalWeightReduction
