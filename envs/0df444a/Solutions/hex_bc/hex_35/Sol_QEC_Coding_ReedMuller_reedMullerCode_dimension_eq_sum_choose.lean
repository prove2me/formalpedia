-- Prove2me | solution 1 for QEC.Coding.ReedMuller.reedMullerCode_dimension_eq_sum_choose
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T13:56:43.359727+00:00
-- url     : https://prove2.me/submissions/a1656adf-4303-495b-92d7-59073fa3a5e6

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_0d.hex_22.Def_QEC_Coding_ReedMuller_Base
import Theorems.hex_c0.hex_d7.Thm_QEC_Coding_ReedMuller_reedMullerCode_dimension_eq_binomialUpTo
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Coding
open QEC.Coding.ReedMuller
open scoped BigOperators
namespace QEC.Coding.ReedMuller
theorem _root_.solution (r m : Nat) :
    Dimension (reedMullerCode r m) =
      ∑ i ∈ Finset.Icc 0 r, Nat.choose m i := by
  simpa [binomialUpTo] using reedMullerCode_dimension_eq_binomialUpTo r m
end QEC.Coding.ReedMuller
