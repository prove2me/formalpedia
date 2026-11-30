-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.diam_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:29:58.371845+00:00
-- url     : https://prove2.me/submissions/b8b8a39b-9b75-4954-bfc4-f99c12a0a6e0

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_37.hex_36.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_cast_zero_of_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
private lemma sl2_entry_det_eq_one (g : SL(2, ℤ)) : mat g 0 0 * mat g 1 1 - mat g 0 1 * mat g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h
end GlobalTheory.HeckeFamilyMatrices.CosetReps
end

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l : ℕ} {d : ZMod N} {σ : SL(2, ℤ)} (hσ : IsDiam N l d σ) :
    ((mat σ 1 0 : ℤ) : ZMod N) = 0 ∧ ((mat σ 1 0 : ℤ) : ZMod l) = 0 ∧ ((mat σ 1 1 : ℤ) : ZMod N) = d ∧
      ((mat σ 0 0 : ℤ) : ZMod N) * d = 1 := by
  obtain ⟨h0, h1⟩ := hσ
  rw [CongruenceSubgroup.Gamma0_mem] at h0
  obtain ⟨hN, hl⟩ := cast_zero_of_mul h0
  refine ⟨hN, hl, h1, ?_⟩
  have e := congrArg (Int.cast : ℤ → ZMod N) (sl2_entry_det_eq_one σ)
  push_cast at e
  linear_combination e - ((mat σ 0 0 : ℤ) : ZMod N) * h1 + ((mat σ 0 1 : ℤ) : ZMod N) * hN
end GlobalTheory.HeckeFamilyMatrices.CosetReps
