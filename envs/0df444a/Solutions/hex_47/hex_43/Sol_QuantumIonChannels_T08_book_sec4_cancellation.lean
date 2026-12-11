-- Prove2me | solution 1 for QuantumIonChannels.T08_book_sec4_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:16:20.551237+00:00
-- url     : https://prove2.me/submissions/72e071f4-b950-4f74-b481-d89bf7eae751

theorem solution (t : Int) :
    (t * t - 1) * (3 * (t * t) - 1) + 2 * t * (t * (3 - t * t)) = (t * t + 1) * (t * t + 1) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  have p1 : t * t * (3 * (t * t)) = 3 * (t * (t * (t * t))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p2 : 2 * t * (t * 3) = 6 * (t * t) := by
    have h6 : (2 : Int) * 3 = 6 := rfl
    calc 2 * t * (t * 3) = (2 * 3) * (t * t) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = 6 * (t * t) := by rw [h6]
  have p3 : 2 * t * (t * (t * t)) = 2 * (t * (t * (t * t))) := by simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have p4 : t * t * (t * t) = t * (t * (t * t)) := by simp only [Int.mul_assoc]
  rw [p1, p2, p3, p4]
  omega
