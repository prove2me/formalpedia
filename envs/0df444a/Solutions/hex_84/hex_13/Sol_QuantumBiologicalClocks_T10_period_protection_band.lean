-- Prove2me | solution 1 for QuantumBiologicalClocks.T10_period_protection_band
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:14:39.288679+00:00
-- url     : https://prove2.me/submissions/d56d01e9-1454-4922-b3f2-a95b2ca0a4d2

theorem solution (Om S two_gp M E : Int)
    (hbd : (S - two_gp) * (S - two_gp) * (M * M) ≤ (8 * Om * E) * (8 * Om * E)) :
    64 * Om * Om * (M * M - E * E) ≤ (64 * Om * Om - (S - two_gp) * (S - two_gp)) * (M * M) := by
  have h1 : (8 * Om * E) * (8 * Om * E) = 64 * Om * Om * (E * E) := by
    have a1 : 8 * Om * E = (8 * Om) * E := rfl
    have a2 : ((8 * Om) * E) * ((8 * Om) * E) = ((8 * Om) * (8 * Om)) * (E * E) := by
      rw [Int.mul_assoc, Int.mul_left_comm E (8 * Om) E, ← Int.mul_assoc]
    have a3 : (8 * Om) * (8 * Om) = 64 * Om * Om := by
      rw [Int.mul_assoc, Int.mul_left_comm Om 8 Om, ← Int.mul_assoc, ← Int.mul_assoc]; rfl
    rw [a1, a2, a3]
  rw [Int.sub_mul, Int.mul_sub]
  omega
