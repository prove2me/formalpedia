-- Prove2me | solution 1 for P2M_GlobalTheory_MellinEntire_le_inv_of_le_one__b1143e9a535b
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:51:05.379988+00:00
-- url     : https://prove2.me/submissions/c2ac156a-650c-43f3-b692-30865517e3af

import Mathlib

theorem solution {t : ℝ} (ht : 0 < t) (h : t ≤ 1) : t ≤ t⁻¹ := by
  calc t ≤ 1 := h
    _ ≤ t⁻¹ := (one_le_inv₀ ht).mpr h
