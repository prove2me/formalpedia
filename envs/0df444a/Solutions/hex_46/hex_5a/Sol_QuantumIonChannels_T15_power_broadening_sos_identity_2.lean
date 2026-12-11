-- Prove2me | solution 2 for QuantumIonChannels.T15_power_broadening_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:18:08.586997+00:00
-- url     : https://prove2.me/submissions/afa11708-2d1e-4d69-b619-e6e6cf003ecd

theorem solution (A y : Int) :
    4 * ((A + y) * (A + y) * (A + y)) - 27 * A * (y * y)
    = (y - 2 * A) * (y - 2 * A) * (4 * y + A) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have h4_2 : (4 : Int) * 2 = 8 := rfl
  have h2_2 : (2 : Int) * 2 = 4 := rfl
  have h2_4 : (2 : Int) * 4 = 8 := rfl
  have h4_4 : (4 : Int) * 4 = 16 := rfl
  have q1 : 4 * (A * A * A) = 4 * (A * (A * A)) := by simp only [Int.mul_assoc]
  have q2 : 4 * (A * A * y) = 4 * (A * (A * y)) := by simp only [Int.mul_assoc]
  have q3 : 4 * (A * y * A) = 4 * (A * (A * y)) := by simp only [Int.mul_assoc, Int.mul_comm]
  have q4 : 4 * (y * A * A) = 4 * (A * (A * y)) := by simp only [Int.mul_assoc, Int.mul_comm]
  have q5 : 4 * (A * y * y) = 4 * (A * (y * y)) := by simp only [Int.mul_assoc]
  have q6 : 4 * (y * A * y) = 4 * (A * (y * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have q7 : 4 * (y * y * A) = 4 * (A * (y * y)) := by simp only [Int.mul_assoc, Int.mul_comm]
  have q8 : 4 * (y * y * y) = 4 * (y * (y * y)) := by simp only [Int.mul_assoc]
  have q9 : 27 * A * (y * y) = 27 * (A * (y * y)) := by simp only [Int.mul_assoc]
  have r1 : y * y * (4 * y) = 4 * (y * (y * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have r2 : y * (2 * A) * (4 * y) = 8 * (A * (y * y)) := by
    calc y * (2 * A) * (4 * y) = (2 * 4) * (A * (y * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 8 * (A * (y * y)) := by rw [h2_4]
  have r3 : 2 * A * y * (4 * y) = 8 * (A * (y * y)) := by
    calc 2 * A * y * (4 * y) = (2 * 4) * (A * (y * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 8 * (A * (y * y)) := by rw [h2_4]
  have r4 : 2 * A * (2 * A) * (4 * y) = 16 * (A * (A * y)) := by
    calc 2 * A * (2 * A) * (4 * y) = (2 * 2 * 4) * (A * (A * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 16 * (A * (A * y)) := by rw [h2_2, h4_4]
  have r5 : y * y * A = A * (y * y) := by simp only [Int.mul_comm]
  have r6 : y * (2 * A) * A = 2 * (A * (A * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have r7 : 2 * A * y * A = 2 * (A * (A * y)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have r8 : 2 * A * (2 * A) * A = 4 * (A * (A * A)) := by
    calc 2 * A * (2 * A) * A = (2 * 2) * (A * (A * A)) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 4 * (A * (A * A)) := by rw [h2_2]
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, r1, r2, r3, r4, r5, r6, r7, r8]
  omega
