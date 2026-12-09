-- Prove2me | solution 1 for GaussianSymplecticCore.symp2_iff_det_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:34:40.87765+00:00
-- url     : https://prove2.me/submissions/f9251be4-08c9-4a78-8df3-be5d725ad578

import Definitions.hex_af.hex_17.Def_GaussianSymplecticCore_8G2ARP

open GaussianSymplecticCore

theorem solution (S : Mat2) : IsSymp2 S ↔ matDet S = 1 := by
  unfold IsSymp2 matMul matTrans J2 matDet
  constructor
  · intro h
    have h12 : (S.a * 0 + S.c * -1) * S.b + (S.a * 1 + S.c * 0) * S.d = 1 :=
      congrArg Mat2.b h
    simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one] at h12
    have hm : S.c * -1 * S.b = -(S.b * S.c) := by
      have : S.c * -1 = -S.c := by omega
      rw [this, Int.neg_mul, Int.mul_comm S.c S.b]
    rw [hm] at h12
    omega
  · intro hdet
    have h00 : (S.a * 0 + S.c * -1) * S.a + (S.a * 1 + S.c * 0) * S.c = 0 := by
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
      have : S.c * -1 * S.a = -(S.a * S.c) := by
        have h1 : S.c * -1 = -S.c := by omega
        rw [h1, Int.neg_mul, Int.mul_comm S.c S.a]
      rw [this]; omega
    have h01 : (S.a * 0 + S.c * -1) * S.b + (S.a * 1 + S.c * 0) * S.d = 1 := by
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
      have : S.c * -1 * S.b = -(S.b * S.c) := by
        have h1 : S.c * -1 = -S.c := by omega
        rw [h1, Int.neg_mul, Int.mul_comm S.c S.b]
      rw [this]; omega
    have h10 : (S.b * 0 + S.d * -1) * S.a + (S.b * 1 + S.d * 0) * S.c = -1 := by
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
      have : S.d * -1 * S.a = -(S.a * S.d) := by
        have h1 : S.d * -1 = -S.d := by omega
        rw [h1, Int.neg_mul, Int.mul_comm S.d S.a]
      rw [this]; omega
    have h11 : (S.b * 0 + S.d * -1) * S.b + (S.b * 1 + S.d * 0) * S.d = 0 := by
      simp only [Int.mul_zero, Int.add_zero, Int.zero_add, Int.mul_one]
      have : S.d * -1 * S.b = -(S.b * S.d) := by
        have h1 : S.d * -1 = -S.d := by omega
        rw [h1, Int.neg_mul, Int.mul_comm S.d S.b]
      rw [this]; omega
    rw [h00, h01, h10, h11]
