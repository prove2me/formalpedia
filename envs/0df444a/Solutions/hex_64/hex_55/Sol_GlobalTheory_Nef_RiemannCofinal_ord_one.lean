-- Prove2me | solution 1 for GlobalTheory.Nef.RiemannCofinal.ord_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:59:24.558899+00:00
-- url     : https://prove2.me/submissions/33005b1a-c461-4313-9df5-6cf428431d02

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_b2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldPlaceIsDVRAndResidueEqGroundStatement
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZeroStatement
import Definitions.hex_e9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsManyBoundedByPowStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldZerosFiniteSumOrderEqFinrankStatement
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannInequalityCofinalFunctionField
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
open GlobalTheory.Nef.RiemannCofinal
variable {k F : Type} [Field k] [Field F] [Algebra k F]
namespace GlobalTheory.Nef.RiemannCofinal
theorem _root_.solution (v : Place k F) : ord v 1 = 0 := by simp [ord]
end GlobalTheory.Nef.RiemannCofinal
