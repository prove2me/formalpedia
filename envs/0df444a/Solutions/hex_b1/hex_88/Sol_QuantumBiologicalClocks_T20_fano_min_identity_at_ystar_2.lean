-- Prove2me | solution 2 for QuantumBiologicalClocks.T20_fano_min_identity_at_ystar
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:17:20.056358+00:00
-- url     : https://prove2.me/submissions/d1736084-a25d-4249-9515-d3cf060998c0

theorem solution (a : Int) :
    (1 + a + (1 + a)) * (1 + a + (1 + a)) = 4 * ((1 + a) * (1 + a)) := by
  have h : 1 + a + (1 + a) = 2 * (1 + a) := by omega
  rw [h, Int.mul_assoc, Int.mul_left_comm (1 + a) 2 (1 + a), ← Int.mul_assoc]; rfl
