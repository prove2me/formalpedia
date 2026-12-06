-- Prove2me | solution 1 for P2M_PositivityTheory_ThKR_pos_hom__f62ffd528a0c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T00:17:18.950469+00:00
-- url     : https://prove2.me/submissions/f58e4413-d531-4220-b294-ecd880bd45c2

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution {H : Type} [Group H] (δ : H →* ℝ≥0) (p : H) : 0 < δ p := by
  refine pos_iff_ne_zero.mpr fun h => ?_
  have h1 : δ (p * p⁻¹) = 1 := by rw [mul_inv_cancel, map_one]
  rw [map_mul, h, zero_mul] at h1
  exact zero_ne_one h1
