-- Prove2me | solution 1 for QuantumKExtendibility.robustness_cauchy_schwarz_dual_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:31:17.166546+00:00
-- url     : https://prove2.me/submissions/f24535a2-fd51-4a41-b7c2-13bc5e5d7feb

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0
import Theorems.hex_af.hex_f0.Thm_QuantumKExtendibility_int_sq_nonneg

open QuantumKExtendibility

theorem solution (km1 S T u v : Int) (hT : 0 ≤ T) :
    km1 * (S * u + T * v) * (S * u + T * v) ≤
      (km1 * (u * u) + T * (v * v)) * (S * S + km1 * T) := by
  have hdiff :
      (km1 * (u * u) + T * (v * v)) * (S * S + km1 * T) -
      km1 * (S * u + T * v) * (S * u + T * v) =
      T * ((km1 * u - S * v) * (km1 * u - S * v)) := by
    have h1 : (km1 * (u * u) + T * (v * v)) * (S * S + km1 * T) =
        km1 * (u * u) * (S * S) + km1 * (u * u) * (km1 * T) +
        T * (v * v) * (S * S) + T * (v * v) * (km1 * T) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]; omega
    have h2 : km1 * (S * u + T * v) * (S * u + T * v) =
        km1 * (S * u * (S * u)) + 2 * (km1 * (S * u * (T * v))) + km1 * (T * v * (T * v)) := by
      have hsq : (S * u + T * v) * (S * u + T * v) =
          S * u * (S * u) + 2 * (S * u * (T * v)) + T * v * (T * v) := by
        rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (T * v) (S * u)]
        have : S * u * (T * v) + S * u * (T * v) = 2 * (S * u * (T * v)) := by rw [Int.two_mul]
        omega
      rw [Int.mul_assoc, hsq, Int.mul_add, Int.mul_add]
      have : km1 * (2 * (S * u * (T * v))) = 2 * (km1 * (S * u * (T * v))) := by ac_rfl
      rw [this]
    have h3 : T * ((km1 * u - S * v) * (km1 * u - S * v)) =
        T * (km1 * u * (km1 * u)) - 2 * (T * (km1 * u * (S * v))) + T * (S * v * (S * v)) := by
      have hsq : (km1 * u - S * v) * (km1 * u - S * v) =
          km1 * u * (km1 * u) - 2 * (km1 * u * (S * v)) + S * v * (S * v) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (S * v) (km1 * u)]
        have : km1 * u * (S * v) + km1 * u * (S * v) = 2 * (km1 * u * (S * v)) := by rw [Int.two_mul]
        omega
      rw [hsq, Int.mul_add, Int.mul_sub]
      have : T * (2 * (km1 * u * (S * v))) = 2 * (T * (km1 * u * (S * v))) := by ac_rfl
      rw [this]
    have ha : km1 * (u * u) * (S * S) = km1 * (S * u * (S * u)) := by ac_rfl
    have hb : km1 * (u * u) * (km1 * T) = T * (km1 * u * (km1 * u)) := by ac_rfl
    have hc : T * (v * v) * (S * S) = T * (S * v * (S * v)) := by ac_rfl
    have hd : T * (v * v) * (km1 * T) = km1 * (T * v * (T * v)) := by ac_rfl
    have he : km1 * (S * u * (T * v)) = T * (km1 * u * (S * v)) := by ac_rfl
    rw [h1, h2, h3, ha, hb, hc, hd, he]
    omega
  have hnn : 0 ≤ T * ((km1 * u - S * v) * (km1 * u - S * v)) :=
    Int.mul_nonneg hT (int_sq_nonneg _)
  omega
