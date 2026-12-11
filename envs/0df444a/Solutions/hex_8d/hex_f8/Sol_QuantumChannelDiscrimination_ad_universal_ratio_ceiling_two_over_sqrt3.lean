-- Prove2me | solution 1 for QuantumChannelDiscrimination.ad_universal_ratio_ceiling_two_over_sqrt3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:07:25.259577+00:00
-- url     : https://prove2.me/submissions/2d61ba32-d1fc-45c9-9583-1e51943f58df

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE
import Theorems.hex_36.hex_5b.Thm_QuantumChannelDiscrimination_int_sq_nonneg

open QuantumChannelDiscrimination

theorem solution (s D : Int) :
    (2 * D - s) * (2 * D - s) - 3 * (D * D - s * s) = (D - 2 * s) * (D - 2 * s) ∧
    0 ≤ (D - 2 * s) * (D - 2 * s) := by
  refine ⟨?_, int_sq_nonneg (D - 2 * s)⟩
  have h1 : (2 * D - s) * (2 * D - s) = 4 * (D * D) - 4 * (D * s) + s * s := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : 2 * D * (2 * D) = 4 * (D * D) := by
      have : (2 : Int) * 2 = 4 := by omega
      calc 2 * D * (2 * D) = (2 * 2) * (D * D) := by ac_rfl
        _ = 4 * (D * D) := by rw [this]
    have hb : 2 * D * s = 2 * (D * s) := by ac_rfl
    have hc : s * (2 * D) = 2 * (D * s) := by ac_rfl
    rw [ha, hb, hc]; omega
  have h2 : (D - 2 * s) * (D - 2 * s) = D * D - 4 * (D * s) + 4 * (s * s) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have ha : D * (2 * s) = 2 * (D * s) := by ac_rfl
    have hb : 2 * s * D = 2 * (D * s) := by ac_rfl
    have hc : 2 * s * (2 * s) = 4 * (s * s) := by
      have : (2 : Int) * 2 = 4 := by omega
      calc 2 * s * (2 * s) = (2 * 2) * (s * s) := by ac_rfl
        _ = 4 * (s * s) := by rw [this]
    rw [ha, hb, hc]; omega
  rw [h1, h2, Int.mul_sub]; omega
