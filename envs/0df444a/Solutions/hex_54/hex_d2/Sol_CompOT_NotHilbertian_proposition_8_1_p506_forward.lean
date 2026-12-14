-- Prove2me | solution 1 for CompOT.NotHilbertian.proposition_8_1_p506_forward
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:47:05.142562+00:00
-- url     : https://prove2.me/submissions/82db0d2e-dfec-4573-9b27-873266169219

import Mathlib
import Definitions.hex_23.hex_0c.Def_WassersteinDRO_Duality_wassersteinDistance
import Definitions.hex_c4.hex_93.Def_CompOT_NotHilbertian_Defs

open CompOT.NotHilbertian
open scoped InnerProductSpace

universe u

theorem solution {Z : Type u} (d : Z → Z → ℝ) (h : IsHilbertian d) :
    IsCondNegDef (fun z z' => d z z' ^ 2) := by
  obtain ⟨H, _, _, _, φ, hd⟩ := h
  constructor
  · intro x y
    simp only [hd, norm_sub_rev (φ x) (φ y)]
  · intro n x r hr
    let v (i : Fin n) := φ (x i)
    have expand (i j : Fin n) :
        r i * r j * d (x i) (x j) ^ 2 =
          (r i * ‖v i‖ ^ 2) * r j + r i * (r j * ‖v j‖ ^ 2) -
            2 * ⟪r i • v i, r j • v j⟫_ℝ := by
      rw [hd, norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
      dsimp [v]
      ring
    calc
      _ = -(2 * ‖∑ i, r i • v i‖ ^ 2) := by
        simp only [expand, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hr, mul_zero, zero_mul,
          zero_add, zero_sub, ← inner_sum, ← sum_inner, real_inner_self_eq_norm_sq]
      _ ≤ 0 := neg_nonpos.mpr (by positivity)
