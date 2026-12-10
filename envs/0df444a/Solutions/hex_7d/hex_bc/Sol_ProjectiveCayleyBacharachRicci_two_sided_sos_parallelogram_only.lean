-- Prove2me | solution 1 for ProjectiveCayleyBacharachRicci.two_sided_sos_parallelogram_only
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T08:04:06.082678+00:00
-- url     : https://prove2.me/submissions/cc00c51a-8264-4a07-a7cc-5862cd166f35

import Definitions.hex_5f.hex_d0.Def_ProjectiveCayleyBacharachRicci_8R5AY7

open ProjectiveCayleyBacharachRicci

theorem solution (a b : Int)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) :
    (a * (a - 1) * (a + 1) = 0 ∧
     b * (b - 1) * (b + 1) = 0 ∧
     a * (a - 1) * (a + 3 * b - 2) = 0 ∧
     b * (b - 1) * (3 * a + b - 2) = 0) ↔
    ((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)) := by
  constructor
  · rintro ⟨h1, h2, h3, _h4⟩
    have ha_pm : a = 1 ∨ a = -1 := by
      have h1' := Int.mul_eq_zero.mp h1
      cases h1' with
      | inl h1a =>
        have h1b := Int.mul_eq_zero.mp h1a
        cases h1b with
        | inl h0 => exact absurd h0 ha0
        | inr h1c => left; omega
      | inr h1d => right; omega
    have hb_pm : b = 1 ∨ b = -1 := by
      have h2' := Int.mul_eq_zero.mp h2
      cases h2' with
      | inl h2a =>
        have h2b := Int.mul_eq_zero.mp h2a
        cases h2b with
        | inl h0 => exact absurd h0 hb0
        | inr h2c => left; omega
      | inr h2d => right; omega
    rcases ha_pm with rfl | rfl <;> rcases hb_pm with rfl | rfl
    · left; exact ⟨rfl, rfl⟩
    · right; right; exact ⟨rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl⟩
    · exfalso; omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
