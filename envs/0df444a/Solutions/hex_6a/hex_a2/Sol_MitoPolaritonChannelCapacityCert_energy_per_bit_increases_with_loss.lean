-- Prove2me | solution 1 for MitoPolaritonChannelCapacityCert.energy_per_bit_increases_with_loss
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:13:45.871657+00:00
-- url     : https://prove2.me/submissions/3806e4a0-4d72-487c-8cf8-3f4930fd1542

theorem solution (E0 e1 e2 : Int)
    (hE : 0 <= E0) (hle : e1 <= e2) :
    E0 * e1 <= E0 * e2 := by
  exact Int.mul_le_mul_of_nonneg_left hle hE
