-- Prove2me | solution 1 for HammingJohnsonCore.hamming_dl_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:27:59.131585+00:00
-- url     : https://prove2.me/submissions/8a175af1-64e5-4c18-9a0b-f22f505044d7

theorem solution (d q : Nat) (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hbound : 2 * (d * (q - 1) + 1) ≤ q ^ d) :
    (d * (q - 2) + 2) + (d - 2) + 1 + (q ^ d - 2 * (d * (q - 1) + 1)) + d + d * (q - 2) + 1 = q ^ d := by
  have h1 : d * (q - 2) + d = d * (q - 1) := by
    have : (q - 2) + 1 = q - 1 := by omega
    calc
      d * (q - 2) + d = d * (q - 2) + d * 1 := by rw [Nat.mul_one]
      _ = d * ((q - 2) + 1) := by rw [← Nat.mul_add]
      _ = d * (q - 1) := by rw [this]
  omega
