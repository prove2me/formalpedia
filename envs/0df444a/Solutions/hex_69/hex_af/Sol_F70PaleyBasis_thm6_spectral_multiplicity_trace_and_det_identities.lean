-- Prove2me | solution 1 for F70PaleyBasis.thm6_spectral_multiplicity_trace_and_det_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:32:27.784981+00:00
-- url     : https://prove2.me/submissions/3b2ec13b-7561-412c-8f55-c40190245486

import Definitions.hex_74.hex_cd.Def_PaleyFourierBasisInversionCore_9BDSTV

open F70PaleyBasis

theorem solution (t : Int) :
    let q : Int := 2 * t + 1
    let m : Int := 2 * t * (t + 1)
    let m1 : Int := t
    let mq : Int := 2 * t * t + t - 1
    let mq2 : Int := 1
    m1 + mq + mq2 = m ∧
    1 * m1 + q * mq + (q * q) * mq2 = m * (q + 1) ∧
    q + (q * q - q - 2) + 1 = q * q - 1 ∧
    1 * q + q * (q * q - q - 2) + (q * q) * 1 = q * (q * q - 1) ∧
    (q * q - q - 2) + 2 = q * (q - 1) := by
  intro q m m1 mq mq2
  have h2m : 2 * m = q * q - 1 := by
    simp only [m, q, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    have h4 : 2 * (2 * t * t) = 2 * t * (2 * t) := by
      rw [Int.mul_comm (2 * t) t, ← Int.mul_assoc]
    omega
  have hm1 : 2 * m1 = q - 1 := by simp only [m1, q]; omega
  have hmq : 2 * mq = q * q - q - 2 := by
    simp only [mq, q, Int.add_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one]
    have h4 : 2 * (2 * t * t) = 2 * t * (2 * t) := by
      rw [Int.mul_comm (2 * t) t, ← Int.mul_assoc]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · have htr2 : 2 * (1 * m1 + q * mq + (q * q) * mq2) = 2 * (m * (q + 1)) := by
      calc 2 * (1 * m1 + q * mq + (q * q) * mq2)
          = 2 * m1 + q * (2 * mq) + 2 * (q * q) := by
            simp only [mq2, Int.one_mul, Int.mul_one, Int.mul_add]
            rw [← Int.mul_assoc 2 q mq, Int.mul_comm 2 q, Int.mul_assoc q 2 mq]
        _ = (q - 1) + q * (q * q - q - 2) + 2 * (q * q) := by rw [hm1, hmq]
        _ = (q * q - 1) * (q + 1) := by
            simp only [Int.sub_mul, Int.mul_add, Int.mul_sub, Int.one_mul, Int.mul_one, Int.mul_assoc]
            omega
        _ = (2 * m) * (q + 1) := by rw [h2m]
        _ = 2 * (m * (q + 1)) := Int.mul_assoc 2 m (q + 1)
    omega
  · omega
  · simp only [Int.one_mul, Int.mul_one, Int.mul_sub]; omega
  · simp only [Int.mul_sub, Int.mul_one]; omega
