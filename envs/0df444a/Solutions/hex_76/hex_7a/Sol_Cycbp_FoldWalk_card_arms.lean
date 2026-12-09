-- Prove2me | solution 1 for Cycbp.FoldWalk.card_arms
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:50:12.524899+00:00
-- url     : https://prove2.me/submissions/fb46f866-7f3e-4c3c-b225-8cbc1b1d0558

import Definitions.hex_9f.hex_62.Def_FMS1_Even_Upper_NonBip_Fold
import Mathlib.Data.Fintype.Card

namespace Cycbp

universe u

private theorem foldCard_le_card {V : Type u} [Fintype V] (n : ℕ) (f : ℕ → V)
    (hf : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ Fintype.card V := by
  have := Fintype.card_le_of_injective (fun i : Fin n => f i) (by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hf i j h j.2 hij
    · exact hf j i h i.2 hij.symm)
  simpa using this

end Cycbp

namespace Cycbp.FoldWalk
end Cycbp.FoldWalk
open Cycbp
universe u

open Cycbp.FoldWalk in
theorem solution {V : Type u} [Fintype V] {G : SimpleGraph V} {u : ℕ → V} {L c : ℕ}
    (h : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (h3 : 3 ≤ L) (hne : u 0 ≠ u L) :
    c + 2 ≤ Fintype.card V ∧ L - c + 2 ≤ Fintype.card V := by
  have hadj : u c ≠ u (c + 1) := G.ne_of_adj (h.walk c hcL)
  constructor
  · refine foldCard_le_card (c + 2) u ?_
    intro i j hij hj e
    have := h.sym i j hij (by omega) e
    have hi : i = c := by omega
    have hj' : j = c + 1 := by omega
    subst hi hj'
    exact hadj e
  · refine foldCard_le_card (L - c + 2) (fun t => if t = 0 then u 0 else u (c + t - 1)) ?_
    intro i j hij hj e
    rw [if_neg (by omega : j ≠ 0)] at e
    by_cases hi : i = 0
    · rw [if_pos hi] at e
      have := h.sym 0 (c + j - 1) (by omega) (by omega) e
      rw [show c + j - 1 = L by omega] at e
      exact hne e
    · rw [if_neg hi] at e
      have := h.sym (c + i - 1) (c + j - 1) (by omega) (by omega) e
      rw [show c + i - 1 = c by omega, show c + j - 1 = c + 1 by omega] at e
      exact hadj e
