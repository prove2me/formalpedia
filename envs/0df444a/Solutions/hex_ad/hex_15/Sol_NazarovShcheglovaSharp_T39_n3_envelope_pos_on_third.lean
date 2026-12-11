-- Prove2me | solution 1 for NazarovShcheglovaSharp.T39_n3_envelope_pos_on_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:27:43.061798+00:00
-- url     : https://prove2.me/submissions/f7013381-e757-4e22-83f7-797a420d9448

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (x D : Int) (hx : 0 ≤ x) (h3x : 3 * x ≤ D) :
    0 ≤ 30 * (D * D * D) - 34 * (D * D * x) - 45 * (D * x * x) - 15 * (x * x * x) := by
  have hD : 0 ≤ D := by omega
  have hD2 : 0 ≤ D * D := Int.mul_nonneg hD hD
  have hD3 : 0 ≤ D * D * D := Int.mul_nonneg hD2 hD
  have h1 : 3 * (D * D * x) ≤ D * D * D := by
    have a := Int.mul_le_mul_of_nonneg_left h3x hD2
    have l : D * D * (3 * x) = 3 * (D * D * x) := by ac_rfl
    omega
  have hsq : 9 * (x * x) ≤ D * D := by
    have a := Int.mul_le_mul h3x h3x (by omega) hD
    have b : 3 * x * (3 * x) = 9 * (x * x) := by
      have : 3 * x * (3 * x) = (3 * 3) * (x * x) := by ac_rfl
      rw [this]; rfl
    omega
  have h2 : 9 * (D * x * x) ≤ D * D * D := by
    have a := Int.mul_le_mul_of_nonneg_left hsq hD
    have l : D * (9 * (x * x)) = 9 * (D * x * x) := by ac_rfl
    have r : D * (D * D) = D * D * D := by ac_rfl
    omega
  have h3 : 27 * (x * x * x) ≤ D * D * D := by
    have a := Int.mul_le_mul hsq h3x (by omega) hD2
    have l : 9 * (x * x) * (3 * x) = 27 * (x * x * x) := by
      have : 9 * (x * x) * (3 * x) = (9 * 3) * (x * x * x) := by ac_rfl
      rw [this]; rfl
    omega
  omega
