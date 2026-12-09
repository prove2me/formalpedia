-- Prove2me | solution 1 for MindUpload.PooledLesions.pooledAblationCompatibility
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T14:53:27.344917+00:00
-- url     : https://prove2.me/submissions/b5dde02a-7d12-48f9-9489-6f7768a82ba9

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace PLSol

def Upper (s t x y z : ℤ) : ℤ :=
  min (min x y) (min (x + y - t) (s - z))

def Downward (a b c x y z t : ℤ) : Prop :=
  (0 ≤ a ∧ a ≤ x ∧ a ≤ y) ∧
  (0 ≤ b ∧ b ≤ x ∧ b ≤ z) ∧
  (0 ≤ c ∧ c ≤ y ∧ c ≤ z) ∧
  (x ≤ t ∧ y ≤ t ∧ z ≤ t) ∧
  (x ≤ a+b ∧ y ≤ a+c ∧ z ≤ b+c) ∧
  (t+a ≤ x+y ∧ t+b ≤ x+z ∧ t+c ≤ y+z)

end PLSol

open PLSol in
theorem solution (s x y z t : ℤ) :
    (∃ a b c : ℤ, a + b + c = s ∧ Downward a b c x y z t) ↔
    (x ≤ t ∧ y ≤ t ∧ z ≤ t) ∧
    (t-z ≤ Upper s t x y z ∧ t-y ≤ Upper s t x z y ∧ t-x ≤ Upper s t y z x) ∧
    (3*t - x - y - z ≤ s ∧ s ≤ Upper s t x y z + Upper s t x z y + Upper s t y z x) := by
  constructor
  · rintro ⟨a, b, c, hs, h⟩
    simp only [Downward] at h
    simp only [Upper]
    omega
  · rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨A, hA⟩ : ∃ A, A = Upper s t x y z := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = Upper s t x z y := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = Upper s t y z x := ⟨_, rfl⟩
    rw [← hA, ← hB, ← hC] at h2 h4
    have hA' : A ≤ x ∧ A ≤ y ∧ A ≤ x + y - t ∧ A ≤ s - z := by
      subst hA; simp only [Upper]; omega
    have hB' : B ≤ x ∧ B ≤ z ∧ B ≤ x + z - t ∧ B ≤ s - y := by
      subst hB; simp only [Upper]; omega
    have hC' : C ≤ y ∧ C ≤ z ∧ C ≤ y + z - t ∧ C ≤ s - x := by
      subst hC; simp only [Upper]; omega
    clear hA hB hC
    obtain ⟨a, ha1, ha2, ha3⟩ : ∃ a, a ≤ A ∧ a ≤ s - (t - y) - (t - x) ∧
        (a = A ∨ a = s - (t - y) - (t - x)) := ⟨min A (s - (t - y) - (t - x)), by omega⟩
    obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, b ≤ B ∧ b ≤ s - a - (t - x) ∧
        (b = B ∨ b = s - a - (t - x)) := ⟨min B (s - a - (t - x)), by omega⟩
    refine ⟨a, b, s - a - b, by ring, ?_⟩
    simp only [Downward]
    omega
