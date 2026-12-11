-- Prove2me | solution 1 for QuantumEcology.T27_mandatory_dephasing_extinction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:19:34.499813+00:00
-- url     : https://prove2.me/submissions/c9ef6d71-6398-4978-b744-7fb1b1505fe4

theorem solution
    (m1 m2 m3 m4 b1 b2 b3 b4 : Int)
    (hm1 : m1 > 0) (hm2 : m2 > 0) (hm3 : m3 > 0) (hm4 : m4 > 0)
    (hcons : m1 * b1 + m2 * b2 + m3 * b3 + m4 * b4 = 0)
    (hsum : b1 + b2 + b3 + b4 > 0) :
    ¬ (b1 ≥ 0 ∧ b2 ≥ 0 ∧ b3 ≥ 0 ∧ b4 ≥ 0) := by
  intro ⟨hb1, hb2, hb3, hb4⟩
  have p1 : m1 * b1 ≥ b1 := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : m1 ≥ 1) hb1
    rw [Int.one_mul] at this
    exact this
  have p2 : m2 * b2 ≥ b2 := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : m2 ≥ 1) hb2
    rw [Int.one_mul] at this
    exact this
  have p3 : m3 * b3 ≥ b3 := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : m3 ≥ 1) hb3
    rw [Int.one_mul] at this
    exact this
  have p4 : m4 * b4 ≥ b4 := by
    have := Int.mul_le_mul_of_nonneg_right (by omega : m4 ≥ 1) hb4
    rw [Int.one_mul] at this
    exact this
  omega
