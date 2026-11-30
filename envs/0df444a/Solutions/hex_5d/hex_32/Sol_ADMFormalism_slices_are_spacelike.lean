-- Prove2me | solution 1 for ADMFormalism.slices_are_spacelike
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T21:02:59.831126+00:00
-- url     : https://prove2.me/submissions/8da59e1b-fb02-455b-a853-c0f0322ba368

import Mathlib
import Definitions.hex_7a.hex_57.Def_ADMFormalism

set_option autoImplicit false
open ADMFormalism

theorem solution (D : ADMFormalism.ADMData) (t : ℝ) (x : ADMFormalism.Spc3)
    (u : ADMFormalism.Spc4) (hu : u.1 = 0) :
    ADMFormalism.admForm D t x u u
      = ∑ i, ∑ j, D.γ t x i j * u.2 i * u.2 j
    ∧ (u.2 ≠ 0 → 0 < ADMFormalism.admForm D t x u u) := by
  have h : ADMFormalism.admForm D t x u u = ∑ i, ∑ j, D.γ t x i j * u.2 i * u.2 j := by
    simp [ADMFormalism.admForm, hu]
  refine ⟨h, fun hne => ?_⟩
  rw [h]
  have := (D.hγpd t x).dotProduct_mulVec_pos hne
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, star_trivial] at this
  exact this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
