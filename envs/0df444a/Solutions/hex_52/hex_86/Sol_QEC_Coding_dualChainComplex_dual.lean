-- Prove2me | solution 1 for QEC.Coding.dualChainComplex_dual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:39:15.441329+00:00
-- url     : https://prove2.me/submissions/62d31445-2589-4c4e-b6e1-549be2faa01c

import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_78.hex_a2.Def_QEC_Coding_ChainComplex_Duality
import Theorems.hex_80.hex_4a.Thm_QEC_Coding_wordLinearMapTranspose_transpose
import Theorems.hex_8e.hex_16.Thm_QEC_Coding_dualChainComplex_boundary1
import Theorems.hex_f5.hex_f0.Thm_QEC_Coding_dualChainComplex_boundary2
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator


attribute [local simp] QEC.Coding.dualChainComplex_boundary1
attribute [local simp] QEC.Coding.dualChainComplex_boundary2

set_option autoImplicit false
open QEC QEC.Coding
universe u v
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
variable {i0 i1 i2 : Type v}
variable [Fintype i0] [Fintype i1] [Fintype i2]
namespace QEC.Coding
theorem _root_.solution
    (K : ChainComplexData F
      (Word F i0) (Word F i1) (Word F i2)) :
    dualChainComplex (dualChainComplex K) = K := by
  cases K with
  | mk boundary1 boundary2 boundary_squared =>
      simp [dualChainComplex, wordLinearMapTranspose_transpose]
end QEC.Coding
