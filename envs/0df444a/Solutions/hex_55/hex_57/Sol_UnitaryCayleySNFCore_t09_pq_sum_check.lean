-- Prove2me | solution 1 for UnitaryCayleySNFCore.t09_pq_sum_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:59:15.869238+00:00
-- url     : https://prove2.me/submissions/dcd50fea-ed21-428f-b089-beb349437ed7

theorem solution (p q : Nat) (hp : p >= 3) (hq : q >= 5) :
    (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1 = p * q := by
  have h1 : (p - 1) * (q - 1) + (p - 1) = (p - 1) * q := by
    have hq1 : q - 1 + 1 = q := by omega
    calc (p - 1) * (q - 1) + (p - 1) = (p - 1) * (q - 1) + (p - 1) * 1 := by rw [Nat.mul_one]
      _ = (p - 1) * ((q - 1) + 1) := (Nat.mul_add (p - 1) (q - 1) 1).symm
      _ = (p - 1) * q := by rw [hq1]
  have hp1 : p - 1 + 1 = p := by omega
  calc (p - 1) * (q - 1) + (p - 1) + (q - 1) + 1
      = (p - 1) * q + q := by omega
    _ = (p - 1) * q + 1 * q := by rw [Nat.one_mul]
    _ = ((p - 1) + 1) * q := (Nat.add_mul (p - 1) 1 q).symm
    _ = p * q := by rw [hp1]
