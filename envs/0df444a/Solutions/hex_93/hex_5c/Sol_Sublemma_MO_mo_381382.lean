-- Prove2me | solution 1 for Sublemma.MO.mo_381382
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:30:38.723783+00:00
-- url     : https://prove2.me/submissions/ebd3dd0f-f96c-4dc2-9cda-8d7fee6571d7

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution : ∀ t s : ℝ, 0 < t →
    let u := 2*t; let v := 1-t^2; let w := 1+t^2
    let a := 1/(1+t^2); let b := 1/(1+t)^2
    w*a = 1 ∧ (u+w)*b = 1 ∧
    ((1-s)*(u*a)+s*(u*b))^2 + ((1-s)*(v*a)+s*(v*b))^2 =
      ((1-s)*(w*a)+s*(w*b))^2 := by
  intro t s ht
  dsimp only
  have h1 : (1 + t ^ 2) ≠ 0 := by positivity
  have h2 : (1 + t) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
    ring
  · field_simp
    ring
