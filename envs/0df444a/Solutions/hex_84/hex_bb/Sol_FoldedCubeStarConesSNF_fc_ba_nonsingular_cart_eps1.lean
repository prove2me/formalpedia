-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:19:23.367672+00:00
-- url     : https://prove2.me/submissions/bb542160-f293-4e52-b392-5a612f3ecaf9

import Theorems.hex_79.hex_67.Thm_FoldedCubeStarConesSNF_pow2_cart_dominates

open FoldedCubeStarConesSNF

theorem solution (a d m : Nat) (ha : 2 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    (a - 1) * ((d + 1) * (d + 1)) < 2 ^ d * a * ((d - 1) * m + d + 1) + (a - 1) * m := by
  have hdom : (d + 1) * (d + 1) < 2 ^ d * ((d - 1) * m + d + 1) := pow2_cart_dominates d m hd hm
  have h1 : (a - 1) * ((d + 1) * (d + 1)) ≤ a * ((d + 1) * (d + 1)) := Nat.mul_le_mul_right _ (by omega)
  have h2 : a * ((d + 1) * (d + 1)) < a * (2 ^ d * ((d - 1) * m + d + 1)) :=
    Nat.mul_lt_mul_of_pos_left hdom (by omega)
  have h3 : a * (2 ^ d * ((d - 1) * m + d + 1)) = 2 ^ d * a * ((d - 1) * m + d + 1) := by
    rw [← Nat.mul_assoc a (2 ^ d), Nat.mul_comm a (2 ^ d)]
  omega
