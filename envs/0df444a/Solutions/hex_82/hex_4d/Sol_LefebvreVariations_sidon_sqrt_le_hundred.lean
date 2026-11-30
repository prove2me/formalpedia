-- Prove2me | solution 1 for LefebvreVariations.sidon_sqrt_le_hundred
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:16:18.368544+00:00
-- url     : https://prove2.me/submissions/f46272f4-20f8-4478-8fe6-12ec75f392ca

import Mathlib
import Definitions.hex_f2.hex_08.Def_Erdos30Basic

lemma lower (N k : ℕ) (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x ∧ x ≤ N)
    (hS : Erdos30.IsSidon (B : Set ℕ)) (hk : B.card = k) : k ≤ Erdos30.h N := by
  rw [← hk]
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun x hx => Finset.mem_Icc.mpr (hB x hx), hS⟩

theorem solution (N : ℕ) (h1 : 1 ≤ N) (h2 : N ≤ 100) :
    N ≤ Erdos30.h N ^ 2 := by
  by_cases hc1 : N ≤ 1
  · have hk := lower N 1 ({1} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 1 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 1 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc2 : N ≤ 4
  · have hk := lower N 2 ({1, 2} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 2 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 2 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc3 : N ≤ 9
  · have hk := lower N 3 ({1, 2, 4} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 4 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 3 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc4 : N ≤ 16
  · have hk := lower N 4 ({1, 2, 5, 7} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 7 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 4 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc5 : N ≤ 25
  · have hk := lower N 5 ({1, 2, 5, 10, 12} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 12 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 5 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc6 : N ≤ 36
  · have hk := lower N 6 ({1, 2, 5, 11, 13, 18} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 18 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 6 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc7 : N ≤ 49
  · have hk := lower N 7 ({1, 2, 5, 11, 19, 24, 26} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 26 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 7 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc8 : N ≤ 64
  · have hk := lower N 8 ({1, 2, 5, 10, 16, 23, 33, 35} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 35 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 8 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc9 : N ≤ 81
  · have hk := lower N 9 ({1, 2, 6, 13, 26, 28, 36, 42, 45} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 45 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 9 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  by_cases hc10 : N ≤ 100
  · have hk := lower N 10 ({1, 2, 7, 11, 24, 27, 35, 42, 54, 56} : Finset ℕ) (by
      intro x hx; have : 1 ≤ x ∧ x ≤ 56 := by revert x; decide
      omega) (by decide) (by decide)
    calc N ≤ 10 ^ 2 := by omega
      _ ≤ Erdos30.h N ^ 2 := Nat.pow_le_pow_left hk 2
  omega
