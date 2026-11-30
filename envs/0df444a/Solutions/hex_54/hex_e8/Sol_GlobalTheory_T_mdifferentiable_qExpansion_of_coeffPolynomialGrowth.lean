-- Prove2me | solution 1 for GlobalTheory.T.mdifferentiable_qExpansion_of_coeffPolynomialGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:15:05.286939+00:00
-- url     : https://prove2.me/submissions/14c186f8-50ac-49a9-bf59-cc774f700667

import Mathlib
import Definitions.hex_04.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableQExpansionOfCoeffPolynomialGrowth
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_50.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableQExpansionOfCoeffPolynomialGrowthStatement
import Theorems.hex_75.hex_0a.Thm_GlobalTheory_EisM_qs_mdifferentiable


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
theorem _root_.solution : ∀ a : ℕ → ℂ, PolyB a → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (qs a) := by
  first | exact @GlobalTheory.EisM.qs_mdifferentiable | exact GlobalTheory.EisM.qs_mdifferentiable | (intros; apply GlobalTheory.EisM.qs_mdifferentiable <;> assumption)
end _root_.GlobalTheory.T
