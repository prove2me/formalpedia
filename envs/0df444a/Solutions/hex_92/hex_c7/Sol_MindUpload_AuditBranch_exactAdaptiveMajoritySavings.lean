-- Prove2me | solution 1 for MindUpload.AuditBranch.exactAdaptiveMajoritySavings
-- status  : ACCEPTED   (prove)
-- author  : @carey
-- created : 2026-12-13T19:21:23.526716+00:00
-- url     : https://prove2.me/submissions/c5476e87-e68d-4ca9-936c-59a1d5a9f870

import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs

theorem solution
    (cB cC n0 n1 dB0 dB1 dC0 dC1 : ℤ) :
    let x0 := cB*n0+cC*dB0
    let x1 := cB*n1+cC*dB1
    let y0 := cC*n0+cB*dC0
    let y1 := cC*n1+cB*dC1
    let fixed := min (x0+x1) (y0+y1)
    let adapt := min fixed (min (x0+y1) (y0+x1))
    let d0 := x0-y0
    let d1 := x1-y1
    2*(fixed-adapt) = |d0|+|d1|-|d0+d1| ∧
    (adapt < fixed ↔ (d0 < 0 ∧ 0 < d1) ∨ (d1 < 0 ∧ 0 < d0)) := by
  intro x0 x1 y0 y1 fixed adapt d0 d1
  -- Only the four branch costs matter. Forgetting how they are built leaves omega
  -- linear atoms instead of the products cB*n0 etc., which it cannot handle.
  clear_value x0 x1 y0 y1
  simp only [fixed, adapt, d0, d1]
  -- Fixing the sign of each difference turns every |·| into a linear term.
  rcases abs_cases (x0 - y0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
  rcases abs_cases (x1 - y1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (x0 - y0 + (x1 - y1)) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rw [h0, h1, h2] <;> omega
