-- Prove2me | solution 1 for GlobalTheory.T.exists_sturmBound_isModularFormCoeffSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:12:26.261653+00:00
-- url     : https://prove2.me/submissions/3dcc6e41-f30a-439c-aee4-ef5880c11c09

import Mathlib
import Definitions.hex_5c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSturmBoundIsModularFormCoeffSeq
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_67.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSturmBoundIsModularFormCoeffSeqStatement
import Theorems.hex_1e.hex_57.Thm_GlobalTheory_EisM_sturm_coef_zero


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
theorem _root_.solution : ∀ (k L N : ℕ) (ε : DirichletCharacter ℂ N), 0 < L → N ∣ L → ∃ B : ℕ, ∀ a, MF k L (ch ε) a → (∀ n < B, a n = 0) → a = 0 := by
  first | exact @GlobalTheory.EisM.sturm_coef_zero | exact GlobalTheory.EisM.sturm_coef_zero | (intros; apply GlobalTheory.EisM.sturm_coef_zero <;> assumption)
end _root_.GlobalTheory.T
