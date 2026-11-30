-- Prove2me | solution 1 for GlobalTheory.T.coef_qExpansionFunctionUpperHalfPlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:41:50.306516+00:00
-- url     : https://prove2.me/submissions/6b704a14-2e12-4466-acbc-78e35b11ce7c

import Mathlib
import Definitions.hex_73.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefQExpansionFunctionUpperHalfPlane
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefQExpansionFunctionUpperHalfPlaneStatement
import Theorems.hex_b3.hex_25.Thm_GlobalTheory_EisM_coef_qs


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
theorem _root_.solution : ∀ a : ℕ → ℂ, PolyB a → ∀ n, coef (qs a) n = a n := by
  first | exact @GlobalTheory.EisM.coef_qs | exact GlobalTheory.EisM.coef_qs | (intros; apply GlobalTheory.EisM.coef_qs <;> assumption)
end _root_.GlobalTheory.T
