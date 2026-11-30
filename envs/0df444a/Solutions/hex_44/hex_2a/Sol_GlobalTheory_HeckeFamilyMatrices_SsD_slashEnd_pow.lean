-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.SsD.slashEnd_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:09:47.896639+00:00
-- url     : https://prove2.me/submissions/af4feb35-2a63-49f1-89c6-c5ffa4783e2e

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_49.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondGenEigenEigen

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.SsD
namespace GlobalTheory.HeckeFamilyMatrices.SsD
theorem _root_.solution (k : ℤ) (σ : SL(2, ℤ)) (j : ℕ) (F : ℍ → ℂ) :
    (slashEnd k σ ^ j) F = F ∣[k] (σ ^ j) := by
  induction j generalizing F with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ', SlashAction.slash_mul]
    rfl
end GlobalTheory.HeckeFamilyMatrices.SsD
