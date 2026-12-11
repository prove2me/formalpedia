-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_ba_nonsingular_ten_eps1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:20:39.59485+00:00
-- url     : https://prove2.me/submissions/b4d0db84-6f3c-480f-857a-8edb594e5f1b

import Theorems.hex_e0.hex_9a.Thm_HypercubeStarConesSNF_pow2_gt_succ

open HypercubeStarConesSNF

theorem solution (a d : Nat) (ha : 2 ≤ a) (hd : 2 ≤ d) :
    (a - 1) * d < 2 ^ (d + 1) * a := by
  have hp : d + 1 < 2 ^ d := pow2_gt_succ d hd
  have hp2 : d < 2 ^ (d + 1) := by
    have : 2 ^ (d + 1) = 2 ^ d * 2 := Nat.pow_succ 2 d
    omega
  have h1 : (a - 1) * d < a * d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have h2 : a * d < a * 2 ^ (d + 1) := Nat.mul_lt_mul_of_pos_left hp2 (by omega)
  rw [Nat.mul_comm (2 ^ (d + 1)) a]
  omega
