-- Prove2me | solution 1 for Sublemma.MO.mo_187699
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:32:01.751476+00:00
-- url     : https://prove2.me/submissions/8b8bc082-8d5d-45d8-a48e-b68e08722cf5

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith

set_option autoImplicit false

theorem solution : ∀ p : ℕ, Nat.Prime p →
    (∀ d : ℕ, d ∣ p → d = 1 ∨ d = p) ∧
    (∀ a b : ℕ, a + p * b = p ↔ (a = p ∧ b = 0) ∨ (a = 0 ∧ b = 1)) := by
  intro p hp
  refine ⟨fun d hd => hp.eq_one_or_self_of_dvd d hd, fun a b => ?_⟩
  constructor
  · intro h
    have hp_pos : 0 < p := hp.pos
    rcases b with _ | _ | b
    · left
      simp only [mul_zero, add_zero] at h
      exact ⟨h, rfl⟩
    · right
      have ha : a = 0 := by nlinarith
      exact ⟨ha, rfl⟩
    · exfalso
      nlinarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
