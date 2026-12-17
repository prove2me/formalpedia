-- Prove2me | solution 1 for WangZeng2026.tournament_spec
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T23:19:37.185679+00:00
-- url     : https://prove2.me/submissions/158eea51-f53a-4f4a-b1ee-6d177bf262d0

import Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
import Mathlib
namespace WangZeng2026

open Finset

theorem _root_.solution (k : ℕ) :
    Loopless (tournament k) ∧ (∀ x y, tournament k x y → ¬ tournament k y x) ∧
      ∀ x, outIn (tournament k) x univ = k + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x h; simp [tournament] at h
  · intro x y h1 h2
    simp only [tournament, Finset.mem_Icc] at h1 h2
    have key : (y - x) + (x - y) = (0 : Fin (2*k+3)) := by abel
    have hv := congrArg Fin.val key
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    omega
  · intro x
    unfold outIn
    calc (univ.filter fun y => tournament k x y).card = (Icc 1 (k+1)).card := by
          apply Finset.card_nbij' (fun y => (y - x).val)
            (fun j : ℕ => if h : j < 2*k+3 then x + (⟨j, h⟩ : Fin (2*k+3)) else x)
          · intro y hy; simpa [tournament] using hy
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            beta_reduce
            rw [dif_pos (by omega)]
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, tournament, add_sub_cancel_left, Finset.mem_Icc]
            omega
          · intro y _
            simp only
            rw [dif_pos (y - x).isLt]
            simp
          · intro j hj
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            simp only
            rw [dif_pos (by omega)]
            simp
      _ = k + 1 := by simp

end WangZeng2026

