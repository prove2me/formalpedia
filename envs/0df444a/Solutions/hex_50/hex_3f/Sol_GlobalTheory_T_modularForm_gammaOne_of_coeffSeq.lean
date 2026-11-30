-- Prove2me | solution 1 for GlobalTheory.T.modularForm_gammaOne_of_coeffSeq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:52:22.874178+00:00
-- url     : https://prove2.me/submissions/6a0cde6e-a287-4226-b358-744e20c73cc7

import Mathlib
import Definitions.hex_44.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGammaOneOfCoeffSeq
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_d2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormGammaOneOfCoeffSeqStatement
import Theorems.hex_b0.hex_54.Thm_GlobalTheory_EisM_modularForm_gammaOne_of_MF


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
theorem _root_.solution : ∀ (k L N : ℕ) (ε : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < L → N ∣ L → MF k L (ch ε) a → ∃ f : ModularForm (Gamma1 L) (k : ℤ), ⇑f = qs a := by
  first | exact @GlobalTheory.EisM.modularForm_gammaOne_of_MF | exact GlobalTheory.EisM.modularForm_gammaOne_of_MF | (intros; apply GlobalTheory.EisM.modularForm_gammaOne_of_MF <;> assumption)
end _root_.GlobalTheory.T
