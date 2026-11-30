-- Prove2me | solution 1 for GlobalTheory.T.polyDegreeSlashAction_right_action_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:23:52.620693+00:00
-- url     : https://prove2.me/submissions/e6a7cad1-82b8-4cff-8ba3-f625ea29d2ff

import Mathlib
import Definitions.hex_4b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionProperties
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_d8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionRightActionPropertiesStatement
import Theorems.hex_fd.hex_6b.Thm_GlobalTheory_HeckeFamilyMatrices_SlPAct_polySlash_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (w : ℕ) (g h : Matrix (Fin 2) (Fin 2) ℤ) (p : ℂ[X]), p ∈ degreeLT ℂ (w + 1) → slP w g p ∈ degreeLT ℂ (w + 1) ∧ slP w (g * h) p = slP w h (slP w g p) ∧ slP w 1 p = p ∧ (slP w g p).map (starRingEnd ℂ) = slP w g (p.map (starRingEnd ℂ)) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_act | exact GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_act | (intros; apply GlobalTheory.HeckeFamilyMatrices.SlPAct.polySlash_act <;> assumption)
end _root_.GlobalTheory.T
