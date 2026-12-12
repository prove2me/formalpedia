-- Prove2me | solution 2 for StrongBMVStabilitySharp.sum_diag_shift_rev
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:46:27.999717+00:00
-- url     : https://prove2.me/submissions/d2709b59-1b2c-4686-a474-014abef244ed

import Mathlib.Tactic
import Definitions.hex_a6.hex_6e.Def_StrongBMVStabilitySharp_8ZYRMA
open StrongBMVStabilitySharp

theorem sI_succ (n : Nat) (f : Nat → Int) : sumInt (n+1) f = sumInt n f + f n := rfl

theorem sI_front (n : Nat) (g : Nat → Int) : sumInt (n+1) g = g 0 + sumInt n (fun i => g (i+1)) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => rw [sI_succ, ih, sI_succ]; ring

theorem sol_rev (n : Nat) (f : Nat → Int) :
    sumInt n (fun i => f (n - 1 - i)) = sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sI_front, sI_succ]
    have e : (fun i => f (k + 1 - 1 - (i+1))) = fun i => f (k - 1 - i) := by funext i; congr 1; omega
    rw [e, Nat.add_sub_cancel, Nat.sub_zero, ih]; ring

theorem sI_add (n : Nat) (f g : Nat → Int) : sumInt n (fun i => f i + g i) = sumInt n f + sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sI_succ, sI_succ, sI_succ, ih]; ring

theorem sI_congr (n : Nat) (f g : Nat → Int) (h : ∀ i, i < n → f i = g i) : sumInt n f = sumInt n g := by
  induction n with
  | zero => rfl
  | succ k ih => rw [sI_succ, sI_succ, ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sol_lin (n : Nat) : 2 * sumInt n (fun i => (i : Int)) = (n : Int) * ((n : Int) - 1) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => rw [sI_succ]; push_cast; nlinarith [ih]

theorem sol_sq (n : Nat) :
    6 * sumInt n (fun i => (i : Int) * (i : Int)) = (n : Int) * ((n : Int) - 1) * (2 * (n : Int) - 1) := by
  induction n with
  | zero => simp [sumInt]
  | succ k ih => rw [sI_succ]; push_cast; nlinarith [ih]

theorem sol_shift (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f j))
      = sumInt (d + 1) (fun j => ((d + 1 - j : Nat) : Int) * f j) := by
  induction d with
  | zero => simp [sumInt]
  | succ k ih =>
    rw [sI_front (k+1)]
    have e : ∀ i, k + 1 - (i+1) = k - i := by intro i; omega
    simp only [e, Nat.sub_zero]
    rw [ih]
    have : sumInt (k + 1 + 1) (fun j => ((k + 1 + 1 - j : Nat) : Int) * f j)
        = sumInt (k+1+1) (fun j => ((k + 1 - j : Nat) : Int) * f j) + sumInt (k+1+1) f := by
      rw [← sI_add]
      apply sI_congr
      intro i hi
      have : k + 1 + 1 - i = (k + 1 - i) + 1 := by omega
      rw [this]; push_cast; ring
    rw [this, sI_succ (k+1) (fun j => ((k + 1 - j : Nat) : Int) * f j)]
    simp
    ring

theorem sI_A (n : Nat) (g : Nat → Int) :
    sumInt (n+1) (fun i => ((n + 1 - i : Nat) : Int) * g i)
      = sumInt n (fun i => ((n - i : Nat) : Int) * g i) + sumInt (n+1) g := by
  have h : sumInt (n+1) (fun i => ((n + 1 - i : Nat) : Int) * g i)
      = sumInt (n+1) (fun i => ((n - i : Nat) : Int) * g i + g i) := by
    apply sI_congr
    intro i hi
    have : n + 1 - i = (n - i) + 1 := by omega
    rw [this]; push_cast; ring
  rw [h, sI_add, sI_succ n (fun i => ((n - i : Nat) : Int) * g i)]
  simp

theorem sol_triM (m : Nat) : 2 * triM m = (m : Int) * ((m : Int) - 1) := by
  unfold triM
  rcases m with _ | n
  · simp [sumInt]
  · have h : ∀ n : Nat, 2 * sumInt n (fun i => ((n - i : Nat) : Int)) = (n : Int) * ((n : Int) + 1) := by
      intro n
      induction n with
      | zero => simp [sumInt]
      | succ k ih =>
        have := sI_A k (fun _ => 1)
        simp only [mul_one] at this
        rw [this]
        have h2 : sumInt (k+1) (fun _ => (1:Int)) = k + 1 := by
          clear this ih; induction k with
          | zero => rfl
          | succ j ihj => rw [sI_succ, ihj]; push_cast; ring
        rw [h2]; push_cast; nlinarith [ih]
    simp only [Nat.add_sub_cancel]
    push_cast
    nlinarith [h n]

theorem sol_triS1 (m : Nat) (hm : m ≥ 1) :
    6 * triS1 m = (m : Int) * ((m : Int) - 1) * ((m : Int) - 2) := by
  unfold triS1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast
  clear hm
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    have := sI_A k (fun i => (i : Int))
    rw [this]
    have h2 := sol_lin (k+1)
    push_cast at h2 ih ⊢
    nlinarith [ih, h2]

theorem sol_triS2 (m : Nat) (hm : m ≥ 1) :
    12 * triS2 m = (m : Int) * ((m : Int) - 1) * ((m : Int) - 1) * ((m : Int) - 2) := by
  unfold triS2
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  push_cast
  clear hm
  induction n with
  | zero => simp [sumInt]
  | succ k ih =>
    have := sI_A k (fun i => (i : Int) * (i : Int))
    rw [this]
    have h2 := sol_sq (k+1)
    push_cast at h2 ih ⊢
    nlinarith [ih, h2]

theorem solution (d : Nat) (f : Nat → Int) :
    sumInt (d + 1) (fun i => sumInt (d - i + 1) (fun j => f (d - i - j)))
      = sumInt (d + 1) (fun k => ((d + 1 - k : Nat) : Int) * f k) := by
  have h : ∀ i, sumInt (d - i + 1) (fun j => f (d - i - j)) = sumInt (d - i + 1) (fun j => f j) := by
    intro i
    have := sol_rev (d - i + 1) f
    simpa using this
  simp only [h]
  exact sol_shift d f
