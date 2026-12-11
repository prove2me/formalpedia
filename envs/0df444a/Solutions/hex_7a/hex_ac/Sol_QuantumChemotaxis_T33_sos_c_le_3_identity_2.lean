-- Prove2me | solution 2 for QuantumChemotaxis.T33_sos_c_le_3_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:06:01.340607+00:00
-- url     : https://prove2.me/submissions/79e32dc6-f2f2-4737-a092-1b65196f6726

theorem solution (w : Int) :
    4 * (16 * ((1 + w) * ((1 + w) * (1 + w))) - 27 * (w * (w + 3))) =
    16 * (w * ((2 * w - 1) * (2 * w - 1))) + 37 * ((2 * w - 1) * (2 * w - 1)) + 27 := by
  have cub : (1 + w) * ((1 + w) * (1 + w)) = 1 + 3 * w + 3 * (w * w) + w * (w * w) := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have prod1 : w * (w + 3) = w * w + 3 * w := by
    rw [Int.mul_add, Int.mul_comm w 3]
  have sq1 : (2 * w - 1) * (2 * w - 1) = 4 * (w * w) - 4 * w + 1 := by
    simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
    have e1 : 2 * w * (2 * w) = 4 * (w * w) := by
      rw [Int.mul_assoc, ← Int.mul_assoc w 2 w, Int.mul_comm w 2, Int.mul_assoc 2 w w, ← Int.mul_assoc 2 2]
      rfl
    rw [e1]
    omega
  have prod2 : w * ((2 * w - 1) * (2 * w - 1)) = 4 * (w * (w * w)) - 4 * (w * w) + w := by
    rw [sq1]
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    have e1 : w * (4 * (w * w)) = 4 * (w * (w * w)) := by
      rw [← Int.mul_assoc, Int.mul_comm w 4, Int.mul_assoc]
    have e2 : w * (4 * w) = 4 * (w * w) := by
      rw [← Int.mul_assoc, Int.mul_comm w 4, Int.mul_assoc]
    rw [e1, e2]
  rw [cub, prod1, prod2, sq1]
  omega
