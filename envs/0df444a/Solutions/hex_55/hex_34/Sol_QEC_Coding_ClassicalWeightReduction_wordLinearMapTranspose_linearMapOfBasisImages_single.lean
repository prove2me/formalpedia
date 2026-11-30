-- Prove2me | solution 1 for QEC.Coding.ClassicalWeightReduction.wordLinearMapTranspose_linearMapOfBasisImages_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T18:10:46.155368+00:00
-- url     : https://prove2.me/submissions/65663cbe-9111-4037-9336-cffa3492f6a3

import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_3e.hex_1c.Def_QEC_Coding_CodeReduction_Classical_Core
import Theorems.hex_17.hex_8d.Thm_QEC_Coding_ClassicalWeightReduction_linearMapOfBasisImages_single
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Coding.ClassicalWeightReduction.linearMapOfBasisImages_single

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ClassicalWeightReduction
open scoped BigOperators
universe u v w
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
variable {Check : Type v} {Bit : Type w}
variable [Fintype Check] [DecidableEq Check]
variable [Fintype Bit] [DecidableEq Bit]
variable (R : Check → Bit → Prop) [DecidableRel R]
omit [DecidableEq F]
namespace QEC.Coding.ClassicalWeightReduction
theorem _root_.solution
    {Source : Type*} {Target : Type*}
    [Fintype Source] [DecidableEq Source]
    [Fintype Target] [DecidableEq Target]
    (image : Source → Word F Target) (q : Target) :
    wordLinearMapTranspose (linearMapOfBasisImages (F := F) image)
        (Pi.single q 1) = fun i => image i q := by
  classical
  ext i
  unfold wordLinearMapTranspose linearMapOfBasisImages
  dsimp
  rw [Fintype.sum_eq_single q]
  · simp only [Pi.single_eq_same, one_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hne
      simp [hne]
    · simp
  · intro q' hne
    simp [hne]
end QEC.Coding.ClassicalWeightReduction
