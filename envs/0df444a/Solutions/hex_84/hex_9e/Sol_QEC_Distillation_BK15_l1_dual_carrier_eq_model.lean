-- Prove2me | solution 1 for QEC.Distillation.BK15.l1_dual_carrier_eq_model
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T01:06:31.906098+00:00
-- url     : https://prove2.me/submissions/27973156-da27-4bc5-9f6c-b3380d0dac9e

import Definitions.hex_66.hex_c4.Def_QEC_Coding_Core_Definitions
import Definitions.hex_21.hex_6d.Def_QEC_Distillation_FifteenQubitH_Code
import Theorems.hex_12.hex_66.Thm_QEC_Distillation_BK15_l1DualModel_dimension
import Theorems.hex_dc.hex_d1.Thm_QEC_Distillation_BK15_L1DualModel_le_L1_dual
import Theorems.hex_9b.hex_58.Thm_QEC_Distillation_BK15_l1_dual_dimension
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
open QEC QEC.Distillation QEC.Distillation.BK15
open QEC Coding
namespace QEC.Distillation.BK15
theorem _root_.solution : L1.dual.carrier = L1DualModel.carrier := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq L1DualModel_le_L1_dual
  simpa only [Dimension_eq_finrank_carrier] using
    l1DualModel_dimension.trans l1_dual_dimension.symm
end QEC.Distillation.BK15
