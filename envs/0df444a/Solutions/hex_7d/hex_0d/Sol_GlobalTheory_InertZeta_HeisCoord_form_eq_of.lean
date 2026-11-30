-- Prove2me | solution 1 for GlobalTheory.InertZeta.HeisCoord.form_eq_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T18:42:31.712553+00:00
-- url     : https://prove2.me/submissions/828c42bd-f6b5-493f-b8af-1cbbe78fc2e0

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_62.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryHeisenbergRadicalCoordinates
import Theorems.hex_d4.hex_d3.Thm_GlobalTheory_InertZeta_HeisCoord_form_apply
import Theorems.hex_e2.hex_89.Thm_GlobalTheory_InertZeta_HeisCoord_antiJ_eq
import Theorems.hex_9e.hex_43.Thm_GlobalTheory_InertZeta_HeisCoord_sum_rev_ite
import Theorems.hex_66.hex_98.Thm_GlobalTheory_InertZeta_HeisCoord_zero_ne_mid
import Theorems.hex_a6.hex_66.Thm_GlobalTheory_InertZeta_HeisCoord_last_ne_mid
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_d5.hex_e2.Thm_GlobalTheory_InertZeta_blk_last
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_InertZeta_blk_mid
import Theorems.hex_58.hex_4d.Thm_GlobalTheory_InertZeta_blk_zero
import Theorems.hex_57.hex_b1.Thm_GlobalTheory_InertZeta_idx_cases
import Theorems.hex_04.hex_6d.Thm_GlobalTheory_InertZeta_mid_injective
import Theorems.hex_8e.hex_34.Thm_GlobalTheory_InertZeta_mid_ne_last
import Theorems.hex_64.hex_8c.Thm_GlobalTheory_InertZeta_mid_ne_zero
import Theorems.hex_0d.hex_25.Thm_GlobalTheory_InertZeta_mid_rev
import Theorems.hex_44.hex_dd.Thm_GlobalTheory_InertZeta_sum_idx
import Theorems.hex_94.hex_6b.Thm_GlobalTheory_InertZeta_val_mid
import Theorems.hex_d1.hex_fd.Thm_GlobalTheory_UnitarySwap_form_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.InertZeta.blk_last
attribute [local simp] GlobalTheory.InertZeta.blk_mid
attribute [local simp] GlobalTheory.InertZeta.blk_zero
attribute [local simp] GlobalTheory.InertZeta.val_mid



set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix GlobalTheory.SatakeWeyl
open GlobalTheory GlobalTheory.InertZeta GlobalTheory.InertZeta.HeisCoord
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {N : ℕ}
namespace GlobalTheory.InertZeta.HeisCoord
theorem _root_.solution (hσσ : ∀ x, σ (σ x) = x) {M : Matrix (Fin (N + 2)) (Fin (N + 2)) L} {r b : Fin N → L} {c : L}
    (h : Shape M r b c) (h1 : ∀ j, b j.rev + σ (r j) = 0) (h2 : c + ∑ k, σ (b k.rev) * b k + σ c = 0) :
    cT σ M * antiJ L (N + 2) * M = antiJ L (N + 2) := by
  obtain ⟨h00, h0m, h0l, hm0, hmm, hml, hl0, hlm, hll⟩ := h
  ext i j
  rw [form_apply, sum_idx, antiJ_eq]
  rcases idx_cases i with rfl | ⟨i, rfl⟩ | rfl <;> rcases idx_cases j with rfl | ⟨j, rfl⟩ | rfl <;>
    simp [Fin.rev_zero, Fin.rev_last, ← mid_rev, h00, h0m, h0l, hm0, hmm, hml, hl0, hlm, hll, sum_rev_ite,
      mid_ne_zero, mid_ne_last, zero_ne_mid, last_ne_mid, mid_injective.eq_iff]
  · by_cases e : i = j.rev
    · subst e; simp
    · rw [if_neg e, if_neg fun e' => e e'.symm]
  · exact h1 i
  · have := congrArg σ (h1 j)
    simp only [map_add, hσσ, map_zero] at this
    linear_combination this
  · exact h2
end GlobalTheory.InertZeta.HeisCoord
