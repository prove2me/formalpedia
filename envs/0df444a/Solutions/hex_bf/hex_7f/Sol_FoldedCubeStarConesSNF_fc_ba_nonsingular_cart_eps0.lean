-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_ba_nonsingular_cart_eps0
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:19:12.194861+00:00
-- url     : https://prove2.me/submissions/e94d95fa-61b3-4713-96c9-0143e1c76380

import Theorems.hex_a4.hex_24.Thm_FoldedCubeStarConesSNF_pow2_ge_8

open FoldedCubeStarConesSNF

theorem solution (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (_hm : 2 ≤ m) :
    0 < 2 ^ d * a * ((d - 1) * m + d + 1) := by
  have hpow : 8 ≤ 2 ^ d := pow2_ge_8 d hd
  have h1 : 0 < 2 ^ d * a := Nat.mul_pos (by omega) (by omega)
  have h2 : 0 < (d - 1) * m + d + 1 := by omega
  exact Nat.mul_pos h1 h2
