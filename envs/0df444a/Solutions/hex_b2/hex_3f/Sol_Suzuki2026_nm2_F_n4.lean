-- Prove2me | solution 1 for Suzuki2026.nm2_F_n4
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T21:11:49.24173+00:00
-- url     : https://prove2.me/submissions/c733e2ae-38fe-425d-b1fa-92978fca774c

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Mathlib
open Suzuki2026

open Matrix

theorem solution :
    (∀ t : ℝ, Finv (theta4 t) = (7 + Real.cos (4 * t)) / 32) ∧
      StrictAntiOn (fun t => Finv (theta4 t)) (Set.Ioo 0 (Real.pi / 4)) := by
  have hF : ∀ t : ℝ, Finv (theta4 t) = (7 + Real.cos (4 * t)) / 32 := by
    intro t
    unfold Finv theta4
    simp only [Fin.sum_univ_four]
    simp [Real.sin_sub, Real.sin_add, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have h4 : Real.cos (4 * t) = 8 * Real.cos t ^ 4 - 8 * Real.cos t ^ 2 + 1 := by
      rw [show 4 * t = 2 * (2 * t) by ring, Real.cos_two_mul, Real.cos_two_mul]
      ring
    have hs : Real.sin t ^ 2 = 1 - Real.cos t ^ 2 := by rw [Real.sin_sq]
    rw [h4]
    norm_num
    have hs4 : Real.sin t ^ 4 = (1 - Real.cos t ^ 2) ^ 2 := by rw [← hs]; ring
    nlinarith [hs, hs4]
  refine ⟨hF, ?_⟩
  intro a ha b hb hab
  simp only [hF]
  have hc : Real.cos (4 * b) < Real.cos (4 * a) := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · linarith [ha.1]
    · linarith [hb.2]
    · linarith
  linarith


