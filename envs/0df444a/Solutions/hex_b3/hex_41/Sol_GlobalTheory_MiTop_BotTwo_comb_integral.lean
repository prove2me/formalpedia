-- Prove2me | solution 1 for GlobalTheory.MiTop.BotTwo.comb_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T11:33:40.732478+00:00
-- url     : https://prove2.me/submissions/4c8c5e96-c2ef-4689-936e-7d7a9b69f81d

import Mathlib
set_option autoImplicit false
open MeasureTheory

theorem solution {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (c α α' : ℂ) (F F' : Y → ℂ)
    (h : ∀ y, α * F y + α' * F' y = 0) : α * (c * ∫ y, F y ∂ν) + α' * (c * ∫ y, F' y ∂ν) = 0 := by
  have h2 : α * (∫ y, F y ∂ν) + α' * (∫ y, F' y ∂ν) = 0 := by
    by_cases hα : α = 0
    · subst hα
      by_cases hα' : α' = 0
      · simp [hα']
      · have : F' = 0 := by
          funext y
          have := h y
          simpa [hα'] using this
        subst this
        simp
    · have hF : F = fun y => -(α' / α) * F' y := by
        funext y
        have := h y
        field_simp
        linear_combination this
      rw [hF, integral_const_mul]
      field_simp
      ring
  linear_combination c * h2
