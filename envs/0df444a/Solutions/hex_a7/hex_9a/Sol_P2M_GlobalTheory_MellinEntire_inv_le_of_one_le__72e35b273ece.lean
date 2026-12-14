-- Prove2me | solution 1 for P2M_GlobalTheory_MellinEntire_inv_le_of_one_le__72e35b273ece
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:49:40.644919+00:00
-- url     : https://prove2.me/submissions/a26ba98e-0e77-406e-a456-a5e3d24d7b1c

import Mathlib

theorem solution {t : ℝ} (h : 1 ≤ t) : t⁻¹ ≤ t := by
  have ht : (0 : ℝ) < t := lt_of_lt_of_le one_pos h
  calc t⁻¹ ≤ 1 := (inv_le_one₀ ht).mpr h
    _ ≤ t := h
