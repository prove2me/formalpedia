-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.atkin_lehner_square_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:09:51.807931+00:00
-- url     : https://prove2.me/submissions/ccc36868-6f7f-4b92-954b-16cc1620332a

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
import Definitions.hex_a4.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OldformLevelRaisingSlashSlashNebentypus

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
theorem _root_.solution (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) :
    wOld N l a b * wOld N l a b = (l : ℤ) • mat (wSqOld N l a b h) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wOld, wSqOld, mat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
end GlobalTheory.HeckeFamilyMatrices
