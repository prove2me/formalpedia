-- Prove2me | solution 1 for GlobalTheory.T.exists_cuspForm_gamma1_of_isCuspFormCoeffSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:14:34.823598+00:00
-- url     : https://prove2.me/submissions/a0e431ae-d37b-40d3-b2f0-1d84c9325240

import Mathlib
import Definitions.hex_ce.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGamma1OfIsCuspFormCoeffSeq
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_fb.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspFormGamma1OfIsCuspFormCoeffSeqStatement
import Theorems.hex_62.hex_0a.Thm_GlobalTheory_EisM_cuspForm_of_CF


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
theorem _root_.solution : ∀ (k L N : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ), 1 ≤ k → 0 < L → N ∣ L → CF k L (ch ε) a → ∃ f : CuspForm (Gamma1 L) (k : ℤ), ⇑f = qs a := by
  first | exact @GlobalTheory.EisM.cuspForm_of_CF | exact GlobalTheory.EisM.cuspForm_of_CF | (intros; apply GlobalTheory.EisM.cuspForm_of_CF <;> assumption)
end _root_.GlobalTheory.T
