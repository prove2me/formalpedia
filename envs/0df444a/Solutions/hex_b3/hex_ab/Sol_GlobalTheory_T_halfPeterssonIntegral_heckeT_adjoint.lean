-- Prove2me | solution 1 for GlobalTheory.T.halfPeterssonIntegral_heckeT_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:04:39.921373+00:00
-- url     : https://prove2.me/submissions/5bf98909-66d5-4f3f-890f-8f0ec20ff811

import Mathlib
import Definitions.hex_71.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralHeckeTAdjoint
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_b7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeterssonIntegralHeckeTAdjointStatement
import Theorems.hex_5b.hex_47.Thm_GlobalTheory_EisM_pet_To_adjoint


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
theorem _root_.solution : ∀ (k L N q : ℕ) (ε : DirichletCharacter ℂ N) (ρ : ℍ → ℝ) (h a : ℕ → ℂ), 1 ≤ k → 0 < L → N ∣ L → q.Prime → ¬ q ∣ L → Wt L ρ → CF k L (ch ε) h → MF k L (ch ε) a → pet k ρ (qs h) (qs (To k (ch ε q) q a)) = ch ε q * pet k ρ (qs (To k (ch ε q) q h)) (qs a) := by
  first | exact @GlobalTheory.EisM.pet_To_adjoint | exact GlobalTheory.EisM.pet_To_adjoint | (intros; apply GlobalTheory.EisM.pet_To_adjoint <;> assumption)
end _root_.GlobalTheory.T
