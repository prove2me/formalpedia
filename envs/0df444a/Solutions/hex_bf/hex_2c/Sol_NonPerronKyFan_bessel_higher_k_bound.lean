-- Prove2me | solution 1 for NonPerronKyFan.bessel_higher_k_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:38:08.427145+00:00
-- url     : https://prove2.me/submissions/29e1e62a-34ae-4a0e-a1a5-0557a89e6e67

import Definitions.hex_de.hex_d8.Def_NonPerronKyFanCore_84NSH4
import Theorems.hex_d2.hex_a6.Thm_NonPerronKyFan_bessel_higher_k_expansion
import Theorems.hex_9b.hex_89.Thm_NonPerronKyFan_int_sq_nonneg
import Theorems.hex_94.hex_62.Thm_NonPerronKyFan_residualSqList_nonneg

open NonPerronKyFan

theorem solution (k : Int) (cs fs : List Int)
    (hlen : cs.length = fs.length)
    (hnorm_c : sumSqList cs = k)
    (horth : dotList cs fs = 0)
    (hnorm_f : sumSqList fs ≤ 1) :
    k * (sumList cs * sumList cs + k * (sumList fs * sumList fs))
      ≤ k * k * (cs.length : Int) := by
  let S0 := sumList cs
  let V1 := sumList fs
  have hnn := residualSqList_nonneg k S0 V1 cs fs
  rw [bessel_higher_k_expansion k S0 V1 cs fs hlen, hnorm_c, horth] at hnn
  have hcoeff : 0 ≤ k * k * (V1 * V1) :=
    Int.mul_nonneg (int_sq_nonneg k) (int_sq_nonneg V1)
  have hmono : k * k * (V1 * V1) * sumSqList fs ≤ k * k * (V1 * V1) * 1 :=
    Int.mul_le_mul_of_nonneg_left hnorm_f hcoeff
  have a1 : S0 * S0 * k = k * (S0 * S0) := Int.mul_comm (S0 * S0) k
  have a2 : 2 * k * S0 * S0 = 2 * (k * (S0 * S0)) := by
    rw [Int.mul_assoc 2 k S0, Int.mul_assoc 2 (k * S0) S0, Int.mul_assoc k S0 S0]
  have a3 : 2 * k * k * V1 * V1 = 2 * (k * k * (V1 * V1)) := by
    rw [Int.mul_assoc 2 k k, Int.mul_assoc 2 (k * k) V1,
        Int.mul_assoc 2 (k * k * V1) V1, Int.mul_assoc (k * k) V1 V1]
  have a4 : k * k * V1 * V1 = k * k * (V1 * V1) := Int.mul_assoc (k * k) V1 V1
  have a5 : k * (S0 * S0 + k * (V1 * V1)) = k * (S0 * S0) + k * k * (V1 * V1) := by
    rw [Int.mul_add, ← Int.mul_assoc k k (V1 * V1)]
  change 0 ≤ k * k * (cs.length : Int) - 2 * k * S0 * S0 - 2 * k * k * V1 * V1
      + S0 * S0 * k + 2 * k * S0 * V1 * 0 + k * k * V1 * V1 * sumSqList fs at hnn
  rw [a1, a2, a3, a4] at hnn
  change k * (S0 * S0 + k * (V1 * V1)) ≤ k * k * (cs.length : Int)
  rw [a5]
  omega
