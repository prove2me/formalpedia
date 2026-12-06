-- Prove2me | solution 1 for GlobalTheory.T.absHalf_mul_and_absHalf_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:25:21.561706+00:00
-- url     : https://prove2.me/submissions/d765554b-c6f2-4042-aee7-91fc5a4c069d

import Mathlib
import Definitions.hex_32.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfMulAndAbsHalfNegOne
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_2a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsHalfMulAndAbsHalfNegOneStatement
import Theorems.hex_b2.hex_00.Thm_GlobalTheory_AbsHalf_absHalf_mul_neg_one
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (w : Pl E), (∀ x y : w.adicCompletion E, x ≠ 0 → y ≠ 0 → absHalf w (x * y) = absHalf w x * absHalf w y) ∧ absHalf w (-1) = 1 := by
  first | exact @GlobalTheory.AbsHalf.absHalf_mul_neg_one | exact GlobalTheory.AbsHalf.absHalf_mul_neg_one | (intros; apply GlobalTheory.AbsHalf.absHalf_mul_neg_one <;> assumption)
end _root_.GlobalTheory.T
