-- Prove2me | solution 1 for GlobalTheory.T.isSmoothFun_and_rightDeriv_eq_leftInvariantVectorField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:47:08.56404+00:00
-- url     : https://prove2.me/submissions/09e6f8bd-0f32-42e2-86cc-243013a0f1f8

import Mathlib
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothFunAndRightDerivEqLeftInvariantVectorField
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_af.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothFunAndRightDerivEqLeftInvariantVectorFieStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a5.hex_58.Thm_GlobalTheory_GlVec_isSmoothFun_and_rightDeriv_eq_vecF
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_HCA_glH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic GlobalTheory.HCAlpha
open scoped ContDiff
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ f : Lie E a → ℂ, ContDiffOn ℝ ∞ f (invSet E a) → (glH E a).IsSmoothFun (fun y : glG E a => f (toL y.1.val)) ∧ ∀ X : glL E a, ContDiffOn ℝ ∞ (vecF E a (toL X.1) f) (invSet E a) ∧ (glH E a).rightDeriv X (fun y : glG E a => f (toL y.1.val)) = fun y : glG E a => vecF E a (toL X.1) f (toL y.1.val) := by
  first | exact @GlobalTheory.GlVec.isSmoothFun_and_rightDeriv_eq_vecF | exact GlobalTheory.GlVec.isSmoothFun_and_rightDeriv_eq_vecF | (intros; apply GlobalTheory.GlVec.isSmoothFun_and_rightDeriv_eq_vecF <;> assumption)
end _root_.GlobalTheory.T
