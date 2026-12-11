-- Prove2me | solution 1 for QuantumKExtendibility.robustness_max_entangled_and_submultiplicativity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:31:50.740964+00:00
-- url     : https://prove2.me/submissions/5cc67ec1-3665-41b4-aca1-04ebde699eb9

import Definitions.hex_d4.hex_0d.Def_QuantumKExtendibility_94EVV0

open QuantumKExtendibility

theorem solution (d k : Int) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    k * d < k * (k + d - 1) ∧
    (k + d - 1) * (k + d - 1) < k * (k + d * d - 1) := by
  refine ⟨?_, ?_⟩
  · have hpos : 0 < k * (k - 1) := Int.mul_pos (by omega) (by omega)
    have hdiff : k * (k + d - 1) - k * d = k * (k - 1) := by
      rw [Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_sub, Int.mul_one]; omega
    omega
  · have hsurplus : k * (k + d * d - 1) - (k + d - 1) * (k + d - 1) = (k - 1) * ((d - 1) * (d - 1)) := by
      have h1 : k * (k + d * d - 1) = k * k + k * (d * d) - k := by
        rw [Int.mul_sub, Int.mul_add, Int.mul_one]
      have h2 : (k + d - 1) * (k + d - 1) =
          k * k + 2 * (k * d) - 2 * k + d * d - 2 * d + 1 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one,
            Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm d k]
        have : k * d + k * d = 2 * (k * d) := by rw [Int.two_mul]
        omega
      have h3 : (k - 1) * ((d - 1) * (d - 1)) =
          k * (d * d) - 2 * (k * d) + k - d * d + 2 * d - 1 := by
        have hd2 : (d - 1) * (d - 1) = d * d - 2 * d + 1 := by
          rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
        rw [hd2, Int.sub_mul, Int.one_mul, Int.mul_add, Int.mul_sub, Int.mul_one]
        have : k * (2 * d) = 2 * (k * d) := by ac_rfl
        rw [this]; omega
      rw [h1, h2, h3]; omega
    have hpos : 0 < (k - 1) * ((d - 1) * (d - 1)) :=
      Int.mul_pos (by omega) (Int.mul_pos (by omega) (by omega))
    omega
