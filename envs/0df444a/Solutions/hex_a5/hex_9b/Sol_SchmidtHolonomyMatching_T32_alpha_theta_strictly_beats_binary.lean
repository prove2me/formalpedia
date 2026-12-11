-- Prove2me | solution 1 for SchmidtHolonomyMatching.T32_alpha_theta_strictly_beats_binary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:39:57.986932+00:00
-- url     : https://prove2.me/submissions/e2a7e168-f6ad-4e4f-9bb5-317b4529651c

theorem solution (d : Int) (hd : 2 ≤ d) :
    (d + 1) * (2 * d - 1) < 2 * (d * d + d - 1) ∧
    d * (2 * d - 1) < 2 * (d * d + d - 1) := by
  constructor
  · have h1 : 2 * (d * d + d - 1) - (d + 1) * (2 * d - 1) = d - 1 := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_one, Int.one_mul]
      rw [Int.mul_left_comm d 2 d]
      omega
    omega
  · have h2 : 2 * (d * d + d - 1) - d * (2 * d - 1) = 3 * d - 2 := by
      simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
      rw [Int.mul_left_comm d 2 d]
      omega
    omega
