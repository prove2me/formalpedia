-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_two_sq_lt_pow2_3d
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:20:06.045302+00:00
-- url     : https://prove2.me/submissions/6d31f2e6-9930-422f-87ff-bfe0aadb3841

import Theorems.hex_ae.hex_31.Thm_HypercubeStarConesSNF_mul_le_mul_both
import Theorems.hex_db.hex_dc.Thm_HypercubeStarConesSNF_pow2_ge_2d_plus_2

open HypercubeStarConesSNF

theorem solution (d : Nat) (hd : 3 ≤ d) :
    2 * ((d + 2) * (d + 2)) < 2 ^ d * (3 * d + 2) := by
  have h2d : 2 * d + 2 ≤ 2 ^ d := pow2_ge_2d_plus_2 d hd
  have hmul : (2 * d + 2) * (3 * d + 2) ≤ 2 ^ d * (3 * d + 2) :=
    Nat.mul_le_mul_right (3 * d + 2) h2d
  have hL : 2 * ((d + 2) * (d + 2)) = 2 * (d * d) + 8 * d + 8 := by
    rw [Nat.add_mul d 2 (d + 2), Nat.mul_add d d 2, Nat.mul_add 2 d 2]
    omega
  have hR : (2 * d + 2) * (3 * d + 2) = 6 * (d * d) + 10 * d + 4 := by
    rw [Nat.add_mul (2 * d) 2 (3 * d + 2), Nat.mul_add (2 * d) (3 * d) 2, Nat.mul_add 2 (3 * d) 2]
    have hm1 : 2 * d * (3 * d) = 6 * (d * d) := by
      rw [Nat.mul_assoc 2 d (3 * d), Nat.mul_left_comm d 3 d, ← Nat.mul_assoc 2 3 (d * d)]
    omega
  have hdd : 9 ≤ d * d := mul_le_mul_both hd hd
  omega
