-- Prove2me | solution 2 for QuantumEpidemiology.T03_amgm_shielding_d2_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:22:44.274862+00:00
-- url     : https://prove2.me/submissions/02612dcb-1d7f-42e2-9dfd-d001141b0114

import Theorems.hex_1c.hex_38.Thm_QuantumEpidemiology_two_mul_eq

open QuantumEpidemiology

theorem solution (l1 l2 : Int) :
    (l1 + l2) * (l1 + l2) - 4 * (l1 * l2) = (l1 - l2) * (l1 - l2) := by
  have h1 : (l1 + l2) * (l1 + l2) = l1 * l1 + 2 * (l1 * l2) + l2 * l2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm l2 l1, two_mul_eq]
    omega
  have h2 : (l1 - l2) * (l1 - l2) = l1 * l1 - 2 * (l1 * l2) + l2 * l2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm l2 l1, two_mul_eq]
    omega
  omega
