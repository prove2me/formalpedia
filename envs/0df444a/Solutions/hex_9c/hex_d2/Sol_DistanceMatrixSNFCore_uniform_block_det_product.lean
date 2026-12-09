-- Prove2me | solution 1 for DistanceMatrixSNFCore.uniform_block_det_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:49:34.185533+00:00
-- url     : https://prove2.me/submissions/9515f645-ebd4-48b2-869d-b3e49c54415c

theorem solution (b q : Nat) (hb : b ≥ 2) :
    q ^ (b - 2) * (b * q * (q - 1)) = b * (q - 1) * q ^ (b - 1) := by
  have hpow : q ^ (b - 1) = q ^ (b - 2) * q := by
    have heq : b - 1 = (b - 2) + 1 := by omega
    rw [heq, Nat.pow_succ]
  rw [hpow]
  calc
    q ^ (b - 2) * (b * q * (q - 1))
      = q ^ (b - 2) * (q * (b * (q - 1))) := by
          rw [Nat.mul_right_comm b q (q - 1), Nat.mul_comm (b * (q - 1)) q]
    _ = (q ^ (b - 2) * q) * (b * (q - 1)) := by rw [Nat.mul_assoc]
    _ = b * (q - 1) * (q ^ (b - 2) * q) := by rw [Nat.mul_comm]
