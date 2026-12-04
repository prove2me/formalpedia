-- Prove2me | solution 1 for LefebvreLemmas.alg_one_sub_mul_isUnit_comm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:40.558327+00:00
-- url     : https://prove2.me/submissions/7c129077-6ac6-4e42-abed-7940c8fdd2d6

import Mathlib

set_option autoImplicit false
theorem solution {R : Type*} [Ring R] (a b : R) (h : IsUnit (1 - a * b)) : IsUnit (1 - b * a) := by
  obtain ⟨c, hc, hc'⟩ := isUnit_iff_exists.mp h
  refine isUnit_iff_exists.mpr ⟨1 + b * c * a, ?_, ?_⟩
  · calc
      _ = 1 + b * ((1 - a * b) * c - 1) * a := by noncomm_ring
      _ = 1 := by simp [hc]
  · calc
      _ = 1 + b * (c * (1 - a * b) - 1) * a := by noncomm_ring
      _ = 1 := by simp [hc']
