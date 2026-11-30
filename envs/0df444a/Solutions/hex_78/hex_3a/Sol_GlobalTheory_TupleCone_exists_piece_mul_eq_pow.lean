-- Prove2me | solution 1 for GlobalTheory.TupleCone.exists_piece_mul_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:42:32.845127+00:00
-- url     : https://prove2.me/submissions/3aeebaa3-ad98-43f5-8c56-6f23a6faa17d

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_f2.hex_35.Thm_GlobalTheory_TupleCone_piece_mul_le
import Theorems.hex_d0.hex_c9.Thm_GlobalTheory_TupleCone_span_pow_le_piece
import Theorems.hex_f6.hex_81.Thm_GlobalTheory_TupleCone_exists_piece_succ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}
variable (o t) [IsDedekindDomain o] [CharZero L] [Algebra.EssFiniteType o L] [Finite σ]
namespace GlobalTheory.TupleCone
theorem _root_.solution : ∃ e : ℕ, 0 < e ∧ ∀ j, 0 < j →
    piece o t (j * e) = piece o t e ^ j := by
  obtain ⟨e, he, h⟩ := exists_piece_succ_eq o t
  have h1 : ∀ d, e ≤ d → ∀ m,
      piece o t (d + m) = Submodule.span o (Set.range t) ^ m * piece o t d := by
    intro d hd m
    induction m with
    | zero => simp
    | succ m ih => rw [← add_assoc, h _ (by omega), ih, pow_succ', mul_assoc]
  refine ⟨e, he, fun j hj => ?_⟩
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    rw [pow_succ', ← ih, Nat.succ_mul]
    refine le_antisymm ?_ ((piece_mul_le _ _).trans (add_comm e _ ▸ le_rfl))
    rw [h1 _ (Nat.le_mul_of_pos_left e hj)]
    exact mul_le_mul' (span_pow_le_piece e) le_rfl
end GlobalTheory.TupleCone
