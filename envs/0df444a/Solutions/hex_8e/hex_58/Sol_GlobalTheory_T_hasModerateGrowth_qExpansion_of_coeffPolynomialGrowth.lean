-- Prove2me | solution 1 for GlobalTheory.T.hasModerateGrowth_qExpansion_of_coeffPolynomialGrowth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:48.032857+00:00
-- url     : https://prove2.me/submissions/a3af07ab-d91f-4f21-97cf-b886af670fbe

import Mathlib
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthQExpansionOfCoeffPolynomialGrow
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_99.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasModerateGrowthQExpansionOfCoeffPolynomialGrowStatement
import Theorems.hex_88.hex_38.Thm_GlobalTheory_EisM_mod_qs_of_polyB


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
theorem _root_.solution : ∀ a : ℕ → ℂ, PolyB a → Mod (qs a) := by
  first | exact @GlobalTheory.EisM.mod_qs_of_polyB | exact GlobalTheory.EisM.mod_qs_of_polyB | (intros; apply GlobalTheory.EisM.mod_qs_of_polyB <;> assumption)
end _root_.GlobalTheory.T
