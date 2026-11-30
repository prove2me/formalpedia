-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.ulF_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:37:06.547364+00:00
-- url     : https://prove2.me/submissions/4af744d3-0e07-4e12-8e1c-52adb11f8bdb

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Theorems.hex_c6.hex_4a.Thm_GlobalTheory_HeckeFamilyMatrices_smul_slash_toGL
import Theorems.hex_21.hex_0f.Thm_GlobalTheory_HeckeFamilyMatrices_ulFam_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution (k : ℤ) (l : ℕ) (hl : 0 < l) (c : ℂ) (F : ℍ → ℂ) : UlF k l (c • F) = c • UlF k l F := by
  simp only [UlF, hkF, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_slash_toGL k _ (ulFam_det l hl j) c F
end GlobalTheory.HeckeFamilyMatrices
