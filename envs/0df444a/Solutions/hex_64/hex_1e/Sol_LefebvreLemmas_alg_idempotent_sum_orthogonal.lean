-- Prove2me | solution 1 for LefebvreLemmas.alg_idempotent_sum_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:41:34.811703+00:00
-- url     : https://prove2.me/submissions/028df6e9-a69c-4a4d-85a2-c6b5a1946460

import Mathlib

set_option autoImplicit false

theorem solution {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (e f : R) (he : e * e = e) (hf : f * f = f)
    (hef : (e + f) * (e + f) = e + f) : e * f = 0 ∧ f * e = 0 := by
  have s : e * f + f * e = 0 := by
    have ex : (e + f) * (e + f) = e * e + e * f + f * e + f * f := by noncomm_ring
    rw [ex, he, hf] at hef
    calc e * f + f * e = (e + e * f + f * e + f) - (e + f) := by abel
      _ = 0 := by rw [hef, sub_self]
  have l : e * f + e * f * e = 0 := by
    calc e * f + e * f * e = e * f + e * (f * e) := by noncomm_ring
      _ = e * e * f + e * (f * e) := by rw [he]
      _ = e * (e * f + f * e) := by noncomm_ring
      _ = 0 := by rw [s, mul_zero]
  have r : e * f * e + f * e = 0 := by
    calc e * f * e + f * e = e * f * e + f * (e * e) := by rw [he]
      _ = (e * f + f * e) * e := by noncomm_ring
      _ = 0 := by rw [s, zero_mul]
  have c : e * f = f * e := by
    calc e * f = (e * f + e * f * e) - (e * f * e + f * e) + f * e := by abel
      _ = f * e := by rw [l, r, sub_self, zero_add]
  have two : (2 : R) * (e * f) = 0 := by
    calc (2 : R) * (e * f) = e * f + e * f := two_mul _
      _ = e * f + f * e := by rw [← c]
      _ = 0 := s
  have ef : e * f = 0 := by
    obtain ⟨u, hu⟩ := h2
    calc e * f = (↑u⁻¹ * ↑u) * (e * f) := by rw [Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * ((2 : R) * (e * f)) := by rw [hu, mul_assoc]
      _ = 0 := by rw [two, mul_zero]
  exact ⟨ef, by rw [← c, ef]⟩
