-- Prove2me | solution 1 for NeutronDiffQ.lemma_31
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:49.258505+00:00
-- url     : https://prove2.me/submissions/1069cfa8-5367-42c2-be85-b9b38477ddb7

import Mathlib

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (u v : E) (hu : u ≠ 0)
    (hv : v ≠ 0) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ / ‖u‖ := by
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  -- Factoring out ‖u‖⁻¹ leaves `u - v` plus a correction along the unit vector `‖v‖⁻¹ • v`.
  have split : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • ((u - v) + (‖v‖ - ‖u‖) • ‖v‖⁻¹ • v) := by
    match_scalars
    · field_simp
    · field_simp
      ring
  have correction : ‖(‖v‖ - ‖u‖) • ‖v‖⁻¹ • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.ne', mul_one,
      Real.norm_eq_abs, abs_sub_comm]
    exact abs_norm_sub_norm_le u v
  calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
      = ‖u‖⁻¹ * ‖(u - v) + (‖v‖ - ‖u‖) • ‖v‖⁻¹ • v‖ := by
        rw [split, norm_smul, norm_inv, norm_norm]
    _ ≤ ‖u‖⁻¹ * (‖u - v‖ + ‖u - v‖) := by
        gcongr
        exact (norm_add_le _ _).trans (by gcongr)
    _ = 2 * ‖u - v‖ / ‖u‖ := by ring
