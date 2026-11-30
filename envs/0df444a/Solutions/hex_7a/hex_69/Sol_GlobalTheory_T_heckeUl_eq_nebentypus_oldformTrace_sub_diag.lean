-- Prove2me | solution 1 for GlobalTheory.T.heckeUl_eq_nebentypus_oldformTrace_sub_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:50:12.819617+00:00
-- url     : https://prove2.me/submissions/dc36a236-8f74-4579-807e-d9b8011a7657

import Mathlib
import Definitions.hex_a9.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlEqNebentypusOldformTraceSubDiag
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_ff.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlEqNebentypusOldformTraceSubDiagStatement
import Theorems.hex_48.hex_64.Thm_GlobalTheory_HeckeFamilyMatrices_ulF_eq_trOld


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (χ : DirichletCharacter ℂ N) (B : ℍ → ℂ), 0 < l → ChiInv k N N χ B → UlF k l B = χ (l : ZMod N) • (trOld k N l a b h (B ∣[k] toGL (dg l 1)) - B ∣[k] toGL (dg l 1)) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.ulF_eq_trOld | exact GlobalTheory.HeckeFamilyMatrices.ulF_eq_trOld | (intros; apply GlobalTheory.HeckeFamilyMatrices.ulF_eq_trOld <;> assumption)
end _root_.GlobalTheory.T
