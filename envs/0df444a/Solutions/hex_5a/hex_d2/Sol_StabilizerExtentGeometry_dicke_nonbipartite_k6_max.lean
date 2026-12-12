-- Prove2me | solution 1 for StabilizerExtentGeometry.dicke_nonbipartite_k6_max
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:05:16.776699+00:00
-- url     : https://prove2.me/submissions/95f4f9b0-9a4a-4d73-a607-64cc28c0120d

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A
import Theorems.hex_28.hex_3c.Thm_StabilizerExtentGeometry_mul_sq_expand

open StabilizerExtentGeometry

theorem solution :
    ∀ v : Nat, 3 ≤ v → 8 * (v * (v - 1)) * (v * (v - 1)) ≤ 225 * 2 ^ (v - 1) := by
  intro v hv
  match v with
  | 0 | 1 | 2 => omega
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | k + 8 =>
    have ih := solution (k + 7) (by omega)
    have hsq : (k + 8) * (k + 8) ≤ 2 * ((k + 6) * (k + 6)) := by
      rw [mul_sq_expand k 8, mul_sq_expand k 6]
      omega
    have hstep : 8 * ((k + 8) * (k + 7)) * ((k + 8) * (k + 7)) ≤
        2 * (8 * ((k + 7) * (k + 6)) * ((k + 7) * (k + 6))) := by
      have h1 : 8 * ((k + 8) * (k + 7)) * ((k + 8) * (k + 7)) =
          (8 * (k + 7) * (k + 7)) * ((k + 8) * (k + 8)) := by ac_rfl
      have h2 : 2 * (8 * ((k + 7) * (k + 6)) * ((k + 7) * (k + 6))) =
          (8 * (k + 7) * (k + 7)) * (2 * ((k + 6) * (k + 6))) := by ac_rfl
      rw [h1, h2]
      exact Nat.mul_le_mul_left _ hsq
    have hpow : 225 * 2 ^ (k + 7) = 2 * (225 * 2 ^ (k + 6)) := by
      rw [Nat.pow_succ]; omega
    have hsub1 : k + 8 - 1 = k + 7 := by omega
    have hsub2 : k + 7 - 1 = k + 6 := by omega
    rw [hsub1, hpow]
    rw [hsub2] at ih
    omega
