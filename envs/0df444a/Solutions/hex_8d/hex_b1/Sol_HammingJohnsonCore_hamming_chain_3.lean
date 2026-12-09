-- Prove2me | solution 1 for HammingJohnsonCore.hamming_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:28:48.617771+00:00
-- url     : https://prove2.me/submissions/c1308a47-5229-4d8e-ab36-9d44f78e6d7d

theorem solution (d q : Nat) :
    (d * (q - 1) * q ^ (d - 1)) ∣ (d * (q - 1) * q ^ (d - 1) * (q ^ (d - 2) * (d * (q - 1) + 1))) :=
  Nat.dvd_mul_right _ _
