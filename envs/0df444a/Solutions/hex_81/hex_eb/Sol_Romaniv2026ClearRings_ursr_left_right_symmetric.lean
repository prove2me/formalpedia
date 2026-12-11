-- Prove2me | solution 1 for Romaniv2026ClearRings.ursr_left_right_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:38:19.05215+00:00
-- url     : https://prove2.me/submissions/b621533e-0ac6-498a-94cd-6a8b69c60959

import Mathlib
import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs

namespace RomAux

open Romaniv2026ClearRings

variable {R : Type} [Ring R]

/-- `1 - pq` is a unit iff `1 - qp` is. -/
theorem isUnit_one_sub_swap {p q : R} (h : IsUnit (1 - p * q)) : IsUnit (1 - q * p) := by
  obtain ⟨u, hu⟩ := h
  have h1 : (1 - p * q) * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
  have h2 : ↑u⁻¹ * (1 - p * q) = 1 := by rw [← hu]; exact u.inv_mul
  refine ⟨⟨1 - q * p, 1 + q * ↑u⁻¹ * p, ?_, ?_⟩, rfl⟩
  · calc (1 - q * p) * (1 + q * ↑u⁻¹ * p)
        = 1 - q * p + q * ((1 - p * q) * ↑u⁻¹) * p := by noncomm_ring
      _ = 1 := by rw [h1]; noncomm_ring
  · calc (1 + q * ↑u⁻¹ * p) * (1 - q * p)
        = 1 - q * p + q * (↑u⁻¹ * (1 - p * q)) * p := by noncomm_ring
      _ = 1 := by rw [h2]; noncomm_ring

/-- Vaserstein: right stable range one implies left stable range one. -/
theorem left_sr_of_right_sr
    (h : ∀ a b x y : R, a * x + b * y = 1 → ∃ z : R, IsUnit (a + b * z)) :
    ∀ a b x y : R, x * a + y * b = 1 → ∃ z : R, IsUnit (a + z * b) := by
  intro a b x y hxy
  have hc : y * b = 1 - x * a := by rw [← hxy]; noncomm_ring
  obtain ⟨z, hz⟩ := h x (y * b) a 1 (by rw [mul_one]; exact hxy)
  obtain ⟨u, hu⟩ := hz
  have hw1 : (↑u⁻¹ : R) * (x + y * b * z) = 1 := by rw [← hu]; exact u.inv_mul
  have hw2 : (x + y * b * z) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact u.mul_inv
  have e1 : (x + z - z * a * x) * (1 - a * z) = (1 - z * a) * (x + y * b * z) := by
    rw [hc]; noncomm_ring
  have e2 : y * b * (x + z - z * a * x) = (x + y * b * z) * (1 - a * x) := by
    rw [hc]; noncomm_ring
  refine ⟨(1 - a * z) * ↑u⁻¹ * y, ⟨⟨a + (1 - a * z) * ↑u⁻¹ * y * b, x + z - z * a * x, ?_, ?_⟩, rfl⟩⟩
  · calc (a + (1 - a * z) * ↑u⁻¹ * y * b) * (x + z - z * a * x)
        = a * (x + z - z * a * x) + (1 - a * z) * ↑u⁻¹ * (y * b * (x + z - z * a * x)) := by
          noncomm_ring
      _ = a * (x + z - z * a * x) + (1 - a * z) * (↑u⁻¹ * (x + y * b * z)) * (1 - a * x) := by
          rw [e2]; noncomm_ring
      _ = 1 := by rw [hw1]; noncomm_ring
  · calc (x + z - z * a * x) * (a + (1 - a * z) * ↑u⁻¹ * y * b)
        = (x + z - z * a * x) * a + ((x + z - z * a * x) * (1 - a * z)) * ↑u⁻¹ * (y * b) := by
          noncomm_ring
      _ = (x + z - z * a * x) * a + (1 - z * a) * ((x + y * b * z) * ↑u⁻¹) * (y * b) := by
          rw [e1]; noncomm_ring
      _ = 1 := by rw [hw2, hc]; noncomm_ring

/-- Mirror image: left stable range one implies right stable range one. -/
theorem right_sr_of_left_sr
    (h : ∀ a b x y : R, x * a + y * b = 1 → ∃ z : R, IsUnit (a + z * b)) :
    ∀ a b x y : R, a * x + b * y = 1 → ∃ z : R, IsUnit (a + b * z) := by
  intro a b x y hxy
  have hc : b * y = 1 - a * x := by rw [← hxy]; noncomm_ring
  obtain ⟨z, hz⟩ := h x (b * y) a 1 (by rw [one_mul]; exact hxy)
  obtain ⟨u, hu⟩ := hz
  have hw1 : (↑u⁻¹ : R) * (x + z * (b * y)) = 1 := by rw [← hu]; exact u.inv_mul
  have hw2 : (x + z * (b * y)) * (↑u⁻¹ : R) = 1 := by rw [← hu]; exact u.mul_inv
  have e1 : (1 - z * a) * (x + z - x * a * z) = (x + z * (b * y)) * (1 - a * z) := by
    rw [hc]; noncomm_ring
  have e2 : (x + z - x * a * z) * (b * y) = (1 - x * a) * (x + z * (b * y)) := by
    rw [hc]; noncomm_ring
  refine ⟨y * ↑u⁻¹ * (1 - z * a),
    ⟨⟨a + b * (y * ↑u⁻¹ * (1 - z * a)), x + z - x * a * z, ?_, ?_⟩, rfl⟩⟩
  · calc (a + b * (y * ↑u⁻¹ * (1 - z * a))) * (x + z - x * a * z)
        = a * (x + z - x * a * z) + (b * y) * ↑u⁻¹ * ((1 - z * a) * (x + z - x * a * z)) := by
          noncomm_ring
      _ = a * (x + z - x * a * z) + (b * y) * (↑u⁻¹ * (x + z * (b * y))) * (1 - a * z) := by
          rw [e1]; noncomm_ring
      _ = 1 := by rw [hw1, hc]; noncomm_ring
  · calc (x + z - x * a * z) * (a + b * (y * ↑u⁻¹ * (1 - z * a)))
        = (x + z - x * a * z) * a + ((x + z - x * a * z) * (b * y)) * ↑u⁻¹ * (1 - z * a) := by
          noncomm_ring
      _ = (x + z - x * a * z) * a + (1 - x * a) * ((x + z * (b * y)) * ↑u⁻¹) * (1 - z * a) := by
          rw [e2]; noncomm_ring
      _ = 1 := by rw [hw2]; noncomm_ring

/-- The symmetric core of both conditions (right-hand form). -/
theorem core_of_right (h : RightURSROne R) (a x : R) :
    ∃ r : R, IsUnitRegular r ∧ IsUnit (1 - a * (x - r)) := by
  obtain ⟨r, hr, hu⟩ := h (1 - a * x) a 1 x (by noncomm_ring)
  refine ⟨r, hr, ?_⟩
  have e : 1 - a * (x - r) = 1 - a * x + a * r := by noncomm_ring
  rw [e]; exact hu

/-- The symmetric core of both conditions (left-hand form). -/
theorem core_of_left (h : LeftURSROne R) (a x : R) :
    ∃ r : R, IsUnitRegular r ∧ IsUnit (1 - (x - r) * a) := by
  obtain ⟨r, hr, hu⟩ := h (1 - x * a) a 1 x (by noncomm_ring)
  refine ⟨r, hr, ?_⟩
  have e : 1 - (x - r) * a = 1 - x * a + r * a := by noncomm_ring
  rw [e]; exact hu

theorem left_of_right (h : RightURSROne R) : LeftURSROne R := by
  intro a b x y hxy
  have sr : ∀ a b x y : R, a * x + b * y = 1 → ∃ z : R, IsUnit (a + b * z) := by
    intro a b x y h'
    obtain ⟨r, -, hu⟩ := h a b x y h'
    exact ⟨r, hu⟩
  obtain ⟨z, hz⟩ := left_sr_of_right_sr sr a b x y hxy
  obtain ⟨u, hu⟩ := hz
  obtain ⟨r, hr, hr'⟩ := core_of_right h (b * ↑u⁻¹) z
  have hr'' : IsUnit (1 - (z - r) * (b * ↑u⁻¹)) := isUnit_one_sub_swap hr'
  refine ⟨r, hr, ?_⟩
  have e : a + r * b = (1 - (z - r) * (b * ↑u⁻¹)) * ↑u := by
    have e' : (1 - (z - r) * (b * ↑u⁻¹)) * (↑u : R) = ↑u - (z - r) * b * (↑u⁻¹ * ↑u) := by
      noncomm_ring
    rw [e', u.inv_mul, mul_one, hu]
    noncomm_ring
  rw [e]
  exact hr''.mul u.isUnit

theorem right_of_left (h : LeftURSROne R) : RightURSROne R := by
  intro a b x y hxy
  have sr : ∀ a b x y : R, x * a + y * b = 1 → ∃ z : R, IsUnit (a + z * b) := by
    intro a b x y h'
    obtain ⟨r, -, hu⟩ := h a b x y h'
    exact ⟨r, hu⟩
  obtain ⟨z, hz⟩ := right_sr_of_left_sr sr a b x y hxy
  obtain ⟨u, hu⟩ := hz
  obtain ⟨r, hr, hr'⟩ := core_of_left h (↑u⁻¹ * b) z
  have hr'' : IsUnit (1 - (↑u⁻¹ * b) * (z - r)) := isUnit_one_sub_swap hr'
  refine ⟨r, hr, ?_⟩
  have e : a + b * r = ↑u * (1 - (↑u⁻¹ * b) * (z - r)) := by
    have e' : (↑u : R) * (1 - (↑u⁻¹ * b) * (z - r)) = ↑u - (↑u * ↑u⁻¹) * b * (z - r) := by
      noncomm_ring
    rw [e', u.mul_inv, one_mul, hu]
    noncomm_ring
  rw [e]
  exact u.isUnit.mul hr''

end RomAux

open Romaniv2026ClearRings
open Matrix

theorem solution (R : Type) [Ring R] : RightURSROne R ↔ LeftURSROne R :=
  ⟨RomAux.left_of_right, RomAux.right_of_left⟩
