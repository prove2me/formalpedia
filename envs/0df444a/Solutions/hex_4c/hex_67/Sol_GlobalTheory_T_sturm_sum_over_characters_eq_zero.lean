-- Prove2me | solution 1 for GlobalTheory.T.sturm_sum_over_characters_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:23:30.703158+00:00
-- url     : https://prove2.me/submissions/61147bd0-00b1-443a-b51c-fffa3f592878

import Mathlib
import Definitions.hex_6f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SturmSumOverCharactersEqZero
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_5d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SturmSumOverCharactersEqZeroStatement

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
theorem _root_.solution : ∀ (k L N : ℕ), 0 < L → N ∣ L → ∃ B : ℕ, ∀ a : DirichletCharacter ℂ N → ℕ → ℂ, (∀ ε, MF k L (ch ε) (a ε)) → (∀ n < B, (∑ ε, a ε) n = 0) → ∑ ε, a ε = 0 := by
  first | exact @GlobalTheory.EisM.sturm_sum_coef_zero | exact GlobalTheory.EisM.sturm_sum_coef_zero | (intros; apply GlobalTheory.EisM.sturm_sum_coef_zero <;> assumption)
end _root_.GlobalTheory.T
