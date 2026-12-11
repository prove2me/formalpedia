-- Prove2me | solution 1 for HeisenbergSU3Chasms.commuting_two_state_cross_term_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:04:02.980891+00:00
-- url     : https://prove2.me/submissions/2277fcf5-c567-4d7e-9732-af4e206fbf67

import Mathlib
import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem sumN_succ' (n : Nat) (f : Nat → Rat) : sumN (n+1) f = sumN n f + f n := rfl

theorem sumN_add' (n : Nat) (f g : Nat → Rat) : sumN n (fun i => f i + g i) = sumN n f + sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN_succ', ih]; ring

theorem sumN_sub' (n : Nat) (f g : Nat → Rat) : sumN n (fun i => f i - g i) = sumN n f - sumN n g := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN_succ', ih]; ring

theorem sumN_div' (n : Nat) (f : Nat → Rat) (c : Rat) : sumN n (fun i => f i / c) = sumN n f / c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN_succ', ih]; ring

theorem sumN_const' (n : Nat) (c : Rat) : sumN n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN_succ', ih]; push_cast; ring

theorem sumN_mul' (n : Nat) (f : Nat → Rat) (c : Rat) : sumN n (fun i => c * f i) = c * sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => simp only [sumN_succ', ih]; ring

theorem sumN_nonneg' (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ sumN n f := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => rw [sumN_succ']; exact add_nonneg (ih fun i hi => h i (by omega)) (h k (by omega))

theorem sumN_eq (n : Nat) (f : Nat → Rat) : sumN n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [sumN]
  | succ k ih => rw [sumN_succ', ih, Finset.sum_range_succ]

theorem sumN_rev' (n : Nat) (f : Nat → Rat) : sumN n (fun c => f (n - 1 - c)) = sumN n f := by
  rw [sumN_eq, sumN_eq]
  exact Finset.sum_range_reflect f n

theorem solution (m : Nat) (N0 : Rat) (N_shift Re_inner : Nat → Rat)
    (hdiff : ∀ c, c < m → 0 ≤ N_shift c + N0 - 2 * Re_inner c) :
    let lhs := sumN m (fun c => (N_shift (m - 1 - c) - N0) / 4 - (Re_inner c - N0) / 2)
    let rhs := sumN m (fun c => (N_shift c + N0 - 2 * Re_inner c) / 4)
    lhs = rhs ∧ 0 ≤ lhs := by
  intro lhs rhs
  have h : lhs = rhs := by
    simp only [lhs, rhs, sumN_eq]
    have := Finset.sum_range_reflect (fun c => (N_shift c - N0) / 4) m
    rw [Finset.sum_sub_distrib, this, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro c _; ring
  refine ⟨h, ?_⟩
  rw [h]
  exact sumN_nonneg' m _ (fun i hi => by have := hdiff i hi; linarith)
