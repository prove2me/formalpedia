-- Prove2me | solution 1 for HammingJohnsonCore.hamming_d_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:27:42.595583+00:00
-- url     : https://prove2.me/submissions/30473b07-5fd9-42f2-a3d1-0c480f422390

theorem solution (d q : Nat) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hbound : d * (q - 1) + 1 ≤ q ^ d) :
    (d * (q - 2) + 2) + (d - 2) + 1 + (q ^ d - (d * (q - 1) + 1)) = q ^ d := by
  have h1 : d * (q - 2) + d = d * (q - 1) := by
    have : (q - 2) + 1 = q - 1 := by omega
    calc
      d * (q - 2) + d = d * (q - 2) + d * 1 := by rw [Nat.mul_one]
      _ = d * ((q - 2) + 1) := by rw [← Nat.mul_add]
      _ = d * (q - 1) := by rw [this]
  omega
