-- Prove2me | solution 1 for Sabau2026.section_param
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:10:29.595482+00:00
-- url     : https://prove2.me/submissions/4d741c15-cc7a-4498-ad3e-0149daf9e707

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

open Matrix in
theorem solution (x : Fin 3 → ℝ) :
    (W0 *ᵥ x + d0) 0 = 0 ↔
      ∃ s₁ s₂ : ℝ, x = ![0, 0, 6 / 19] + s₁ • ![1, -3, 0] + s₂ • ![1, 0, 2] := by
  simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, W0, d0]
  simp
  constructor
  · intro h
    refine ⟨-x 1 / 3, (x 2 - 6 / 19) / 2, ?_⟩
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro ⟨s₁, s₂, rfl⟩
    simp
    ring


