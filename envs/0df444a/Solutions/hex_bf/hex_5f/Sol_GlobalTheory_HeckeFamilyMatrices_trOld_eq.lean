-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.trOld_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:47:31.479874+00:00
-- url     : https://prove2.me/submissions/826d5440-d6b8-443a-b7d2-769c1e0ffbd6

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformTraceToGammaOneEqHeckeUlLevelRaising
import Theorems.hex_4e.hex_81.Thm_GlobalTheory_HeckeFamilyMatrices_wOld_mul_ulFam
import Theorems.hex_76.hex_e5.Thm_GlobalTheory_HeckeFamilyMatrices_wOld_det
import Theorems.hex_c3.hex_1f.Thm_GlobalTheory_HeckeFamilyMatrices_mat_det_pos
import Theorems.hex_be.hex_97.Thm_GlobalTheory_HeckeFamilyMatrices_slash_SL_eq
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_HeckeFamilyMatrices_slash_toGL_smul
import Theorems.hex_b9.hex_54.Thm_GlobalTheory_HeckeFamilyMatrices_toGL_mul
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
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution : ∀ (N l : ℕ) (k : ℤ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) (G : ℍ → ℂ), 0 < l →
    trOld k N l a b h G = G + ((l : ℂ) ^ (2 - k)) • UlF k l (G ∣[k] toGL (wOld N l a b)) := by
  intro N l k a b h G hl
  have hW : 0 < (wOld N l a b).det := by rw [wOld_det N l a b h]; exact_mod_cast hl
  have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold trOld
  congr 1
  rw [UlF, hkF, Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← SlashAction.slash_mul, ← toGL_mul _ _ hW.ne' (ulFam_det l hl j).ne']
  have e : wOld N l a b * ulFam l j = (l : ℤ) • mat (gaOld N l a b h j) := wOld_mul_ulFam N l a b h j
  rw [e, slash_toGL_smul k l hl _ (mat_det_pos _), smul_smul, ← zpow_add₀ hl', slash_SL_eq]
  simp
end GlobalTheory.HeckeFamilyMatrices
