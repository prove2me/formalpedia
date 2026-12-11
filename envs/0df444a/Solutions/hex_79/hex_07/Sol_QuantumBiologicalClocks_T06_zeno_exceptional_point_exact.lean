-- Prove2me | solution 1 for QuantumBiologicalClocks.T06_zeno_exceptional_point_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:13:42.854906+00:00
-- url     : https://prove2.me/submissions/a417d364-3c25-49bc-a2cc-9c79f54ed5a9

theorem solution (Om S : Int) :
    64 * Om * Om - (S - (S + 8 * Om)) * (S - (S + 8 * Om)) = 0 := by
  have h : S - (S + 8 * Om) = -(8 * Om) := by omega
  rw [h, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  have h2 : (8 * Om) * (8 * Om) = 64 * (Om * Om) := by
    rw [Int.mul_assoc, Int.mul_left_comm Om 8 Om, ← Int.mul_assoc]; rfl
  have h3 : 64 * Om * Om = 64 * (Om * Om) := Int.mul_assoc 64 Om Om
  omega
