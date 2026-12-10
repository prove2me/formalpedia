-- Prove2me | solution 1 for Romaniv2026ClearRings.oq2_iii_to_iv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:57:57.681033+00:00
-- url     : https://prove2.me/submissions/b6584f64-5321-4a45-9003-ef369273db3f

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [Ring R] (hsr : LeftStableRangeOne R)
    (h : ∀ p q : R, ∃ r : R, IsUnitRegular r ∧ IsUnit (1 + (q - r) * p)) : LeftURSROne R := by
  intro a b x y hxy
  obtain ⟨z, hz⟩ := hsr a b x y hxy
  obtain ⟨U, hU⟩ := hz
  obtain ⟨r, ⟨v, hv, hrv⟩, hr⟩ := h b (-(↑U⁻¹ * z))
  refine ⟨-(↑U * r), ⟨-(v * ↑U⁻¹), ?_, ?_⟩, ?_⟩
  · exact (hv.mul U⁻¹.isUnit).neg
  · calc -(↑U * r) * -(v * ↑U⁻¹) * -(↑U * r) = -(↑U * (r * v * (↑U⁻¹ * ↑U) * r)) := by noncomm_ring
      _ = -(↑U * r) := by rw [Units.inv_mul, mul_one, hrv]
  · have : a + -(↑U * r) * b = ↑U * (1 + (-(↑U⁻¹ * z) - r) * b) := by
      have e : (↑U : R) = a + z * b := hU
      calc a + -(↑U * r) * b = (a + z * b) - ↑U * (↑U⁻¹ * z) * b - ↑U * r * b := by
            rw [← mul_assoc (↑U : R) (↑U⁻¹ : R), Units.mul_inv, one_mul]; noncomm_ring
        _ = _ := by rw [← e]; noncomm_ring
    rw [this]
    exact U.isUnit.mul hr
