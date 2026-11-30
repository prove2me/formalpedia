-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.slMk_mem_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:19:56.245168+00:00
-- url     : https://prove2.me/submissions/94f8bcd4-cbf2-4a0d-9b1c-bc114d8c65b2

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_e0.hex_27.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_lev_iff
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l : ℕ} {a b c d : ℤ} (h : a * d - b * c = 1) (ha : (a : ZMod N) = 1)
    (hd : (d : ZMod N) = 1) (hc : (c : ZMod N) = 0) (hcl : (c : ZMod l) = 0) : slMk a b c d h ∈ Lev N l := by
  rw [lev_iff, mat_slMk]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa
end GlobalTheory.HeckeFamilyMatrices.CosetReps
