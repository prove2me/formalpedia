-- Prove2me | solution 2 for QuantumEpigenetics.T21_no_equilibrium_oscillatory
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:04:14.611769+00:00
-- url     : https://prove2.me/submissions/d11bed15-6370-4dcf-9b0e-4573ee8aeb2f

import Theorems.hex_1e.hex_6d.Thm_QuantumEpigenetics_sq_nonneg
import Theorems.hex_69.hex_03.Thm_QuantumEpigenetics_sq_sub_eq

open QuantumEpigenetics

theorem solution (s g w : Int) (hosc : g * g < 4 * (w * w)) :
    0 < 4 * (s * s - g * s + w * w) := by
  have hid : 4 * (s * s - g * s + w * w) = (2 * s - g) * (2 * s - g) + (4 * (w * w) - g * g) := by
    rw [sq_sub_eq]
    have h1 : 2 * s * (2 * s) = 4 * (s * s) := by
      rw [Int.mul_assoc 2 s (2 * s), ← Int.mul_assoc s 2 s, Int.mul_comm s 2,
          Int.mul_assoc 2 s s, ← Int.mul_assoc 2 2]; rfl
    have h2 : 2 * (2 * s * g) = 4 * (g * s) := by
      rw [Int.mul_assoc 2 s g, Int.mul_comm s g, ← Int.mul_assoc 2 2]; rfl
    rw [h1, h2]
    omega
  rw [hid]
  have hsq := sq_nonneg (2 * s - g)
  omega
