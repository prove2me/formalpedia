-- Prove2me | solution 2 for LefebvreLemmas.alg_one_sub_mul_isUnit_comm
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:43:10.715228+00:00
-- url     : https://prove2.me/submissions/001fa6ac-7b6d-45c4-b8b0-6a2ae8cc639e

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [Ring R] (a b : R) (h : IsUnit (1 - a * b)) : IsUnit (1 - b * a) := by
  obtain ⟨u, hu⟩ := h
  have h1 : (1 - a * b) * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  have h2 : ↑u⁻¹ * (1 - a * b) = 1 := by rw [← hu, Units.inv_mul]
  refine ⟨⟨1 - b * a, 1 + b * ↑u⁻¹ * a, ?_, ?_⟩, rfl⟩
  · calc (1 - b * a) * (1 + b * ↑u⁻¹ * a) = 1 - b * a + b * ((1 - a * b) * ↑u⁻¹) * a := by
          noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc (1 + b * ↑u⁻¹ * a) * (1 - b * a) = 1 - b * a + b * (↑u⁻¹ * (1 - a * b)) * a := by
          noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring
