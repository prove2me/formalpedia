-- Prove2me | solution 1 for GlobalTheory.T.smoothedSiegelUnit_modularGroupT_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:40:03.464165+00:00
-- url     : https://prove2.me/submissions/bcc8183f-7270-45a6-849e-376a29c33eb3

import Mathlib
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmul
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_6b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmulStatement
import Theorems.hex_d6.hex_a5.Thm_GlobalTheory_Sieg_sg_T_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (c : ℕ) (x : Fin 2 → ℚ) (τ : ℍ), sg c x (ModularGroup.T • τ) = sg c (act x ModularGroup.T) τ := by
  first | exact @GlobalTheory.Sieg.sg_T_smul | exact GlobalTheory.Sieg.sg_T_smul | (intros; apply GlobalTheory.Sieg.sg_T_smul <;> assumption)
end _root_.GlobalTheory.T
