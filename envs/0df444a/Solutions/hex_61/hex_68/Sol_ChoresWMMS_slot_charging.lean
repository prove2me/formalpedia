-- Prove2me | solution 1 for ChoresWMMS.slot_charging
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:57:16.855369+00:00
-- url     : https://prove2.me/submissions/46bde3e7-85aa-431a-b3d0-073455b761cd

import Mathlib

open Finset

theorem solution (n : ℕ) (x c : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k) (hc : ∀ j k, j ≤ k → c k ≤ c j)
    (X : ℕ → ℝ) (hXdef : ∀ k, X k = ∑ j ∈ range k, x j)
    (F : ℕ → ℝ → ℝ) (hFdef : ∀ s z, F s z = min (max (z - s) 0) 1) (s h : ℕ)
    (hpos : 0 < F (s + 1) (X (h + 1)) - F (s + 1) (X h)) :
    c h * (F s (X n) - F s (X 0)) ≤ ∑ k ∈ range n, c k * (F s (X (k + 1)) - F s (X k)) := by
  have hXmono : Monotone X := by
    intro a b hab
    rw [hXdef, hXdef]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (fun j _ _ => hx j)
  have hFmono : ∀ s : ℕ, Monotone (F s) := by
    intro s a b hab
    rw [hFdef, hFdef]
    exact min_le_min_right _ (max_le_max_right _ (by linarith))
  have htel : ∑ k ∈ range n, (F s (X (k + 1)) - F s (X k)) = F s (X n) - F s (X 0) :=
    Finset.sum_range_sub (fun k => F s (X k)) n
  rw [← htel, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hov : 0 ≤ F s (X (k + 1)) - F s (X k) :=
    sub_nonneg.mpr (hFmono s (hXmono (Nat.le_succ k)))
  rcases eq_or_lt_of_le hov with h0 | hlt
  · rw [← h0]; simp
  · have hk1 : X k < (s : ℝ) + 1 := by
      by_contra hge; push Not at hge
      have := hXmono (Nat.le_succ k)
      have e1 : F s (X k) = 1 := by
        rw [hFdef, max_eq_left (by linarith), min_eq_right (by linarith)]
      have e2 : F s (X (k + 1)) = 1 := by
        rw [hFdef, max_eq_left (by linarith), min_eq_right (by linarith)]
      rw [e1, e2] at hlt; simp at hlt
    have hh1 : ((s + 1 : ℕ) : ℝ) < X (h + 1) := by
      by_contra hle; push Not at hle
      have := hXmono (Nat.le_succ h)
      have e1 : F (s + 1) (X (h + 1)) = 0 := by
        rw [hFdef, max_eq_right (by linarith)]; simp
      have e2 : F (s + 1) (X h) = 0 := by
        rw [hFdef, max_eq_right (by linarith)]; simp
      rw [e1, e2] at hpos; simp at hpos
    have hkh : k ≤ h := by
      by_contra hkh; push Not at hkh
      have := hXmono (show h + 1 ≤ k by omega)
      push_cast at hh1
      linarith
    exact mul_le_mul_of_nonneg_right (hc k h hkh) hov
