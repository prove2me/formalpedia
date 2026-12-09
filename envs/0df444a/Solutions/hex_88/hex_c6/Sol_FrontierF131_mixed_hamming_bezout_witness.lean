-- Prove2me | solution 1 for FrontierF131.mixed_hamming_bezout_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:46:24.822816+00:00
-- url     : https://prove2.me/submissions/84868d25-82b7-4336-a719-edefeb2559a9

theorem solution (q P : Int) :
    q * P - (q - 1) * P = P := by
  have h1 : (q - 1) * P = q * P - 1 * P := Int.sub_mul q 1 P
  rw [h1, Int.one_mul]
  omega
