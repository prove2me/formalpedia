-- Prove2me | solution 2 for OV82.sumRange_bool_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:47:19.402651+00:00
-- url     : https://prove2.me/submissions/7416201c-ec26-424c-b9c1-d0bcdc896e74

import Mathlib
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem sumRange_bool_bounds (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) :
    0 ≤ sumRange g m ∧ sumRange g m ≤ (m : Int) + 1 := by
  induction m with
  | zero => have := hbool 0 (Nat.le_refl _); simp [sumRange]; omega
  | succ n ih =>
    have h := ih (fun k hk => hbool k (by omega))
    have := hbool (n+1) (Nat.le_refl _)
    simp only [sumRange]; push_cast; omega

theorem solution (g : Nat → Int) (m : Nat)
    (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1) (hsum : sumRange g m = 0) :
    ∀ k, k ≤ m → g k = 0 := by
  induction m with
  | zero => intro k hk; have : k = 0 := by omega
            subst this; simpa [sumRange] using hsum
  | succ n ih =>
    have hb := sumRange_bool_bounds g n (fun k hk => hbool k (by omega))
    have := hbool (n+1) (Nat.le_refl _)
    simp only [sumRange] at hsum
    have h0 : sumRange g n = 0 := by omega
    intro k hk
    rcases Nat.lt_or_ge k (n+1) with h | h
    · exact ih (fun k hk => hbool k (by omega)) h0 k (by omega)
    · have : k = n+1 := by omega
      subst this; omega
