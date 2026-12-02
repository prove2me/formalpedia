-- Prove2me | solution 2 for Miyadera2026.W_sign
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-02T17:14:46.578839+00:00
-- url     : https://prove2.me/submissions/2adeb817-ca2a-4d4a-9339-026759ec100b

import Theorems.hex_6b.hex_91.Thm_Miyadera2026_W_formula
import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Mathlib.Tactic.NormNum.NatFib

namespace Miyadera2026

private abbrev F (x : ℕ) : ℤ := Nat.fib x

private theorem fibZ_nat (x : ℕ) : fibZ (x : ℤ) = F x := by
  simp [fibZ]

private theorem fib_recurrence (x : ℕ) : F (x + 2) = F x + F (x + 1) := by
  exact_mod_cast Nat.fib_add_two (n := x)

private theorem fib_recurrence_prev (x : ℕ) (hx : 1 ≤ x) :
    F (x + 1) = F (x - 1) + F x := by
  exact_mod_cast Nat.fib_add_one (n := x) (by omega)

private theorem fib_three_steps (x : ℕ) : F (x + 3) = F x + 2 * F (x + 1) := by
  have h := fib_recurrence (x + 1)
  change F (x + 3) = F (x + 1) + F (x + 2) at h
  rw [h, fib_recurrence]
  omega

private theorem fib_mono_int {x y : ℕ} (h : x ≤ y) : F x ≤ F y := by
  exact_mod_cast Nat.fib_mono h

private theorem fib_pos_int {x : ℕ} (h : 0 < x) : 0 < F x := by
  exact_mod_cast Nat.fib_pos.mpr h

private theorem mod_three (m : ℕ) : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by
  omega

private theorem g_mod_zero (m x : ℕ) (h : m % 3 = 0) :
    g m x = F x + F (x + 2) := by
  simp only [g, if_pos h, lucas, add_sub_cancel_right, fibZ_nat]
  rw [show (x : ℤ) + 1 + 1 = ((x + 2 : ℕ) : ℤ) by push_cast; omega, fibZ_nat]

private theorem g_mod_one (m x : ℕ) (h : m % 3 = 1) (hx : 1 ≤ x) :
    g m x = F (x - 1) := by
  simp only [g, if_neg (show m % 3 ≠ 0 by omega), if_pos h]
  have hcast : ((x - 1 : ℕ) : ℤ) = (x : ℤ) - 1 := by omega
  rw [← hcast, fibZ_nat]

private theorem g_mod_two (m x : ℕ) (h : m % 3 = 2) : g m x = -F (x + 3) := by
  simp only [g, if_neg (show m % 3 ≠ 0 by omega), if_neg (show m % 3 ≠ 1 by omega)]
  rw [show (x : ℤ) + 3 = ((x + 3 : ℕ) : ℤ) by push_cast; omega, fibZ_nat]

private theorem g_at_boundary (m : ℕ) : -2 ≤ g m 0 ∧ -3 ≤ g m 1 ∧ g m 2 ≤ 4 := by
  rcases mod_three m with h | h | h
  · norm_num [g_mod_zero, h]
  · rw [g_mod_one m 1 h (by decide), g_mod_one m 2 h (by decide)]
    norm_num [g, h, show m % 3 ≠ 0 by omega, fibZ]
  · norm_num [g_mod_two, h]

-- Each correction fits into one copy of the Fibonacci product in the interior.
private theorem product_add_g_pos (m x : ℕ) (hm : 3 ≤ m) (hx : 3 ≤ x) :
    0 < F m * F x + g m x := by
  have hm_pos := fib_pos_int (x := m) (by omega)
  have hx_pos := fib_pos_int (x := x) (by omega)
  have hprod := mul_pos hm_pos hx_pos
  rcases mod_three m with h | h | h
  · rw [g_mod_zero m x h]
    exact add_pos hprod (add_pos hx_pos (fib_pos_int (by omega)))
  · rw [g_mod_one m x h (by omega)]
    exact add_pos hprod (fib_pos_int (by omega))
  · rw [g_mod_two m x h, ← sub_eq_add_neg, sub_pos]
    have hm_five : 5 ≤ F m := by
      calc
        5 = F 5 := rfl
        _ ≤ F m := fib_mono_int (x := 5) (y := m) (by omega)
    have hx_strict : F (x - 1) < F x := by
      have hstep := Nat.fib_lt_fib_succ (n := x - 1) (by omega)
      rw [show x - 1 + 1 = x by omega] at hstep
      exact_mod_cast hstep
    have hbound : F (x + 3) < 5 * F x := by
      rw [fib_three_steps, fib_recurrence_prev x (by omega)]
      omega
    exact hbound.trans_le (mul_le_mul_of_nonneg_right hm_five hx_pos.le)

private def expression (l m : ℕ) : ℤ := 2 * F l * F m + g m l + g l m

private theorem expression_comm (l m : ℕ) : expression l m = expression m l := by
  unfold expression
  ring

private theorem expression_sign_ordered (l m : ℕ) (hs : 6 ≤ l + m) (hlm : l ≤ m) :
    if l = 2 ∨ m = 2 then expression l m < 0 else 0 < expression l m := by
  have hm : 3 ≤ m := by omega
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ 3 ≤ l by omega) with hl | hl | hl | hl
  · subst l
    rw [if_neg (by omega)]
    have hsmall := (g_at_boundary m).1
    have hlarge : 3 ≤ F m := by
      calc
        3 = F 4 := rfl
        _ ≤ F m := fib_mono_int (x := 4) (y := m) (by omega)
    have hnext := fib_pos_int (x := m + 2) (by omega)
    unfold expression
    rw [g_mod_zero 0 m (by decide)]
    norm_num
    omega
  · subst l
    rw [if_neg (by omega)]
    have hsmall := (g_at_boundary m).2.1
    have hlarge : 2 ≤ F m := by
      calc
        2 = F 3 := rfl
        _ ≤ F m := fib_mono_int (x := 3) (y := m) (by omega)
    have hprev := fib_pos_int (x := m - 1) (by omega)
    unfold expression
    rw [g_mod_one 1 m (by decide) (by omega)]
    norm_num
    omega
  · subst l
    rw [if_pos (Or.inl rfl)]
    have hsmall := (g_at_boundary m).2.2
    have hlarge : 5 ≤ F (m + 1) := by
      calc
        5 = F 5 := rfl
        _ ≤ F (m + 1) := fib_mono_int (x := 5) (y := m + 1) (by omega)
    have hstep := fib_mono_int (x := m) (y := m + 1) (by omega)
    unfold expression
    rw [g_mod_two 2 m (by decide), fib_three_steps]
    norm_num
    omega
  · rw [if_neg (by omega)]
    have hleft := product_add_g_pos l m hl hm
    have hright := product_add_g_pos m l hm hl
    rw [mul_comm (F m) (F l)] at hright
    unfold expression
    linarith

private theorem expression_sign (l m : ℕ) (hs : 6 ≤ l + m) :
    if l = 2 ∨ m = 2 then expression l m < 0 else 0 < expression l m := by
  by_cases hlm : l ≤ m
  · exact expression_sign_ordered l m hs hlm
  · have hrev := expression_sign_ordered m l (by omega) (by omega)
    have hor : (m = 2 ∨ l = 2) ↔ (l = 2 ∨ m = 2) := or_comm
    simpa only [expression_comm m l, hor] using hrev

/-- The sign pattern of `W`, assuming the published Fibonacci formula. -/
private theorem W_sign_of_formula
    (W_formula : ∀ (n : ℕ) (i : Fin n),
      W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
        g i.val (n - 1 - i.val))
    (n : ℕ) (hn : 7 ≤ n) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i) := by
  have hi := i.isLt
  have hsum : 6 ≤ i.val + (n - 1 - i.val) := by omega
  have hindex : (i.val = 2 ∨ n - 1 - i.val = 2) ↔ (i.val = 2 ∨ i.val + 3 = n) := by
    omega
  have hcast : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
  have hvalue : W n i = expression i.val (n - 1 - i.val) := by
    have hf := W_formula n i
    rw [← hcast, fibZ_nat, fibZ_nat] at hf
    exact hf
  have hs := expression_sign i.val (n - 1 - i.val) hsum
  constructor
  · intro h
    rw [if_pos (hindex.mpr h), ← hvalue] at hs
    exact hs
  · intro h
    rw [if_neg (fun he => h (hindex.mp he)), ← hvalue] at hs
    exact hs

end Miyadera2026

open Miyadera2026

theorem solution (n : ℕ) (hn : 7 ≤ n) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧
    (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i) :=
  W_sign_of_formula W_formula n hn i
