-- Prove2me | solution 1 for GlobalTheory.T.zs_monomial_ratio_eq_mul_dep_eis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:24:46.932804+00:00
-- url     : https://prove2.me/submissions/7a004a3b-0eb4-454f-b903-29b5c42b9423

import Mathlib
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEis
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_Chapter
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ZsEqMulDepEisStatement
import Theorems.hex_24.hex_00.Thm_GlobalTheory_zs_eq_mul_dep_eis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k l j : ℕ) (u v A A' : ℤ → ℂ) (c c' : ℂ), j + 2 ≤ k → Zs k l u v (fun x y => A x * A' y * ((y : ℂ) / x) ^ j) = mul (dep l (eis (k - 1 - j) c A u)) (dep l (eis (j + 1) c' (fun y => A' y * v y) fun _ => 1)) := by
  first | exact @GlobalTheory.zs_eq_mul_dep_eis | exact GlobalTheory.zs_eq_mul_dep_eis | (intros; apply GlobalTheory.zs_eq_mul_dep_eis <;> assumption)
end _root_.GlobalTheory.T
