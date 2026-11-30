-- Prove2me | solution 1 for QEC.Coding.ProductExpansion.parityCheckCode_generatorImageParityCheck_distance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T11:03:37.440864+00:00
-- url     : https://prove2.me/submissions/2cda481c-0f6d-47b6-8ca0-c850ee7cca92

import Definitions.hex_37.hex_62.Def_QEC_Coding_ExpanderCodes_ProductExpansion
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_74.hex_98.Def_QEC_Coding_ExpanderCodes_ProductExpansionProbability
import Theorems.hex_a9.hex_f8.Thm_QEC_Coding_ProductExpansion_parityCheckCode_generatorImageParityCheck_carrier
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_a0.hex_17.Thm_QEC_Coding_ProductExpansion_HammingWeight_neg
import Theorems.hex_55.hex_8e.Thm_QEC_Coding_ProductExpansion_column_transpose
import Theorems.hex_c4.hex_9e.Thm_QEC_Coding_ProductExpansion_row_transpose
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Coding.ProductExpansion.HammingWeight_neg
attribute [local simp] QEC.Coding.ProductExpansion.column_transpose
attribute [local simp] QEC.Coding.ProductExpansion.row_transpose
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProductExpansion
universe u v
variable {F : Type u} {W R R' : Type v}
variable [Field F] [Fintype F] [DecidableEq F]
variable [Fintype W] [Fintype R] [Fintype R']
omit [Fintype R']
namespace QEC.Coding.ProductExpansion
theorem _root_.solution
    (g : Matrix R W F) (d : Nat)
    (hImage : ∀ a : Word F R, a ≠ 0 →
      d ≤ HammingWeight (g.transpose.mulVec a)) :
    ∀ c : Word F W,
      c ∈ (parityCheckCode (generatorImageParityCheck g)).carrier →
      c ≠ 0 → d ≤ HammingWeight c := by
  classical
  intro c hc hcNonzero
  rw [parityCheckCode_generatorImageParityCheck_carrier] at hc
  rcases hc with ⟨a, rfl⟩
  rw [Matrix.toLin'_apply]
  apply hImage a
  intro ha
  subst a
  simp at hcNonzero
end QEC.Coding.ProductExpansion
