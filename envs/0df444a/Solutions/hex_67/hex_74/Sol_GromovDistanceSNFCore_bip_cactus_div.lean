-- Prove2me | solution 1 for GromovDistanceSNFCore.bip_cactus_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:08:32.452976+00:00
-- url     : https://prove2.me/submissions/4c45873e-adc7-4d26-bbc6-0aa275d9aecc

theorem solution (K : Nat) :
    2 ∣ 2 * K :=
  Nat.dvd_mul_right 2 K
