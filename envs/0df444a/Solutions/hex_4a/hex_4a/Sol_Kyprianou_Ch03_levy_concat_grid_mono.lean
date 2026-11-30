-- Prove2me | solution 1 for Kyprianou.Ch03.levy_concat_grid_mono
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:03:36.254243+00:00
-- url     : https://prove2.me/submissions/6aeb5a26-b10f-4676-994b-fd1882c74fea

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open scoped NNReal
set_option autoImplicit false

theorem solution
    (τ : NNReal)
    (k : ℕ) (e : Fin (k + 1) → NNReal) (he_mono : Monotone e)
    (helast : e (Fin.last k) = τ)
    (m : ℕ) (lags : Fin (m + 1) → NNReal) (hlags : Monotone lags) (_h0 : lags 0 = 0) :
    let n := k + m
    let times : Fin (n + 1) → NNReal := fun i =>
      if h : (i : ℕ) ≤ k then e ⟨i, Nat.lt_succ_of_le h⟩
      else τ + lags ⟨(i : ℕ) - k, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add'.mpr (Nat.lt_succ_iff.mp i.is_lt))⟩
    Monotone times := by
  intro n times a b hab
  by_cases hb : (b : ℕ) ≤ k
  · have ha : (a : ℕ) ≤ k :=
      le_trans (show (a : ℕ) ≤ (b : ℕ) from Fin.val_fin_le.mp hab) hb
    dsimp [times]
    rw [dif_pos ha, dif_pos hb]
    exact he_mono (Fin.val_fin_le.mpr (Fin.val_fin_le.mp hab))
  · dsimp [times]
    rw [dif_neg hb]
    by_cases ha : (a : ℕ) ≤ k
    · rw [dif_pos ha]
      refine le_trans (he_mono (Fin.le_last _)) ?_
      rw [helast]; exact le_add_of_nonneg_right (bot_le : (0 : NNReal) ≤ _)
    · rw [dif_neg ha]
      exact add_le_add le_rfl (hlags (Fin.val_fin_le.mpr
        (Nat.sub_le_sub_right (Fin.val_fin_le.mp hab) k)))
