-- Prove2me | solution 1 for F70PaleyBasis.bm_inv_core
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:30:40.761152+00:00
-- url     : https://prove2.me/submissions/26167eb0-f402-450e-a7fe-235c09d6ecaf

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem solution (q m : Int) (h2m : 2 * m = q * q - 1) :
    bmMul q m ⟨q, -1, 2⟩ ⟨q, q, -2⟩ = bmI (q * q) ∧
    bmMul q m (bmMul q m (bmSub ⟨q, -1, 2⟩ (bmI 1)) (bmSub ⟨q, -1, 2⟩ (bmI q)))
              (bmSub ⟨q, -1, 2⟩ (bmI (q * q))) = ⟨0, 0, 0⟩ := by
  have h1 : bmMul q m ⟨q, -1, 2⟩ ⟨q, q, -2⟩ = bmI (q * q) := by
    simp only [bmMul, bmI]
    congr 1
    · simp only [Int.sub_mul, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one]
      omega
    · have hm4 : m * 2 * (-2) = -(2 * (2 * m)) := by
        calc m * 2 * (-2) = -(2 * (m * 2)) := by rw [Int.mul_neg, Int.mul_comm (m * 2) 2]
          _ = -(2 * (2 * m)) := by rw [Int.mul_comm m 2]
      have hq2 : q * (2 * q) = 2 * (q * q) := by
        rw [← Int.mul_assoc, Int.mul_comm q 2, Int.mul_assoc]
      rw [hm4, h2m]
      simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one]
      rw [hq2]
      omega
  have hstep : bmMul q m (bmSub ⟨q, -1, 2⟩ (bmI 1)) (bmSub ⟨q, -1, 2⟩ (bmI q)) = ⟨0, 0, 2 * q * (q - 1)⟩ := by
    simp only [bmMul, bmSub, bmI, Int.sub_zero, Int.sub_self, Int.mul_zero]
    congr 1
    · simp only [Int.mul_neg, Int.mul_one]; omega
    · have hm4 : m * 2 * 2 = 2 * (2 * m) := by
        calc m * 2 * 2 = 2 * (m * 2) := Int.mul_comm (m * 2) 2
          _ = 2 * (2 * m) := by rw [Int.mul_comm m 2]
      have hq2 : 2 * q * q = 2 * (q * q) := Int.mul_assoc 2 q q
      rw [hm4, h2m]
      simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.neg_mul, Int.mul_neg, Int.one_mul, Int.mul_one]
      rw [hq2]
      omega
  have h2 : bmMul q m (bmMul q m (bmSub ⟨q, -1, 2⟩ (bmI 1)) (bmSub ⟨q, -1, 2⟩ (bmI q)))
            (bmSub ⟨q, -1, 2⟩ (bmI (q * q))) = ⟨0, 0, 0⟩ := by
    rw [hstep]
    simp only [bmMul, bmSub, bmI, Int.sub_zero, Int.zero_mul, Int.mul_zero, Int.zero_add, Int.add_zero]
    congr 1
    have hzero : (q - q * q) + (q - 1) * (-1) + 2 * m = 0 := by rw [h2m]; omega
    let K : Int := 2 * q * (q - 1)
    change K * (q - q * q) + (q - 1) * (K * (-1)) + m * K * 2 = 0
    calc K * (q - q * q) + (q - 1) * (K * (-1)) + m * K * 2
        = K * (q - q * q) + K * ((q - 1) * (-1)) + K * (2 * m) := by
          have ha : (q - 1) * (K * (-1)) = K * ((q - 1) * (-1)) := by
            rw [← Int.mul_assoc, Int.mul_comm (q - 1) K, Int.mul_assoc]
          have hb : m * K * 2 = K * (2 * m) := by
            rw [Int.mul_comm m K, Int.mul_assoc, Int.mul_comm m 2]
          rw [ha, hb]
      _ = K * ((q - q * q) + (q - 1) * (-1) + 2 * m) := by rw [Int.mul_add, Int.mul_add]
      _ = 0 := by rw [hzero, Int.mul_zero]
  exact ⟨h1, h2⟩
