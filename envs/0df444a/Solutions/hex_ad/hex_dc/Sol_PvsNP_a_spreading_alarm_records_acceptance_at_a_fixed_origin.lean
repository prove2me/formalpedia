-- Prove2me | solution 1 for PvsNP.a_spreading_alarm_records_acceptance_at_a_fixed_origin
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:19:05.212022+00:00
-- url     : https://prove2.me/submissions/597020a0-178d-4409-9903-a9d9c13ff196

import Mathlib

namespace PvsNP.AcceptAlarm

/-- An alarm advances one cell in either direction per tick and stays on after arrival. -/
theorem arrival_iff
    (accepts alarm : ℕ → ℤ → Prop)
    (initial : ∀ p, ¬ alarm 0 p)
    (step : ∀ t p, alarm (t + 1) p ↔
      alarm t p ∨ alarm t (p - 1) ∨ alarm t (p + 1) ∨ accepts t p) :
    ∀ t p, alarm t p ↔ ∃ s : ℕ, ∃ q : ℤ, accepts s q ∧ |q - p| + s < (t : ℤ) := by
  intro t
  induction t with
  | zero =>
      intro p
      constructor
      · exact fun hp => (initial p hp).elim
      · rintro ⟨s, q, _, bound⟩
        have distance := abs_nonneg (q - p)
        omega
  | succ t ih =>
      intro p
      rw [step, ih p, ih (p - 1), ih (p + 1)]
      constructor
      · rintro (⟨s, q, good, h⟩ | ⟨s, q, good, h⟩ | ⟨s, q, good, h⟩ | good)
        · exact ⟨s, q, good, by omega⟩
        · refine ⟨s, q, good, ?_⟩
          have bound : |q - p| ≤ |q - (p - 1)| + 1 := by
            calc
              |q - p| = |(q - (p - 1)) + (-1)| := by
                congr 1
                omega
              _ ≤ |q - (p - 1)| + 1 := by simpa using abs_add_le (q - (p - 1)) (-1)
          omega
        · refine ⟨s, q, good, ?_⟩
          have bound : |q - p| ≤ |q - (p + 1)| + 1 := by
            calc
              |q - p| = |(q - (p + 1)) + 1| := by
                congr 1
                omega
              _ ≤ |q - (p + 1)| + 1 := by simpa using abs_add_le (q - (p + 1)) 1
          omega
        · exact ⟨t, p, good, by simp⟩
      · rintro ⟨s, q, good, bound⟩
        have nonnegative := abs_nonneg (q - p)
        by_cases latest : s = t
        · subst s
          have atSite : q = p := by
            have zeroDistance : |q - p| = 0 := by omega
            have := abs_eq_zero.mp zeroDistance
            omega
          subst q
          exact Or.inr (Or.inr (Or.inr good))
        by_cases atSite : q = p
        · subst q
          exact Or.inl ⟨s, p, good, by simp at bound ⊢; omega⟩
        · rcases lt_or_gt_of_ne atSite with left | right
          · refine Or.inr (Or.inl ⟨s, q, good, ?_⟩)
            rw [abs_of_nonpos (by omega : q - (p - 1) ≤ 0)]
            rw [abs_of_nonpos (by omega : q - p ≤ 0)] at bound
            omega
          · refine Or.inr (Or.inr (Or.inl ⟨s, q, good, ?_⟩))
            rw [abs_of_nonneg (by omega : 0 ≤ q - (p + 1))]
            rw [abs_of_nonneg (by omega : 0 ≤ q - p)] at bound
            omega

/-- A bounded acceptance event can be read at the origin after twice the bound plus one. -/
theorem at_origin_iff
    (accepts alarm : ℕ → ℤ → Prop)
    (initial : ∀ p, ¬ alarm 0 p)
    (step : ∀ t p, alarm (t + 1) p ↔
      alarm t p ∨ alarm t (p - 1) ∨ alarm t (p + 1) ∨ accepts t p)
    (bound : ℕ)
    (events : ∀ s q, accepts s q → s ≤ bound ∧ |q| ≤ (s : ℤ)) :
    alarm (2 * bound + 1) 0 ↔ ∃ s q, accepts s q := by
  rw [arrival_iff accepts alarm initial step]
  constructor
  · rintro ⟨s, q, good, _⟩
    exact ⟨s, q, good⟩
  · rintro ⟨s, q, good⟩
    obtain ⟨timeBound, locationBound⟩ := events s q good
    exact ⟨s, q, good, by simp only [sub_zero]; omega⟩

end PvsNP.AcceptAlarm

theorem solution (accepts alarm : ℕ → ℤ → Prop)
    (initial : ∀ p, ¬ alarm 0 p)
    (step : ∀ t p, alarm (t + 1) p ↔
      alarm t p ∨ alarm t (p - 1) ∨ alarm t (p + 1) ∨ accepts t p)
    (bound : ℕ)
    (events : ∀ s q, accepts s q → s ≤ bound ∧ |q| ≤ (s : ℤ)) :
    alarm (2 * bound + 1) 0 ↔ ∃ s q, accepts s q := by
  exact PvsNP.AcceptAlarm.at_origin_iff accepts alarm initial step bound events
