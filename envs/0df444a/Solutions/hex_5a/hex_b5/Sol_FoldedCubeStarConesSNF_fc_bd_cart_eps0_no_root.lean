-- Prove2me | solution 1 for FoldedCubeStarConesSNF.fc_bd_cart_eps0_no_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:20:13.302276+00:00
-- url     : https://prove2.me/submissions/10e672f8-470e-455d-aea3-9f760b1bf948

import Theorems.hex_a4.hex_24.Thm_FoldedCubeStarConesSNF_pow2_ge_8
import Theorems.hex_0c.hex_4e.Thm_FoldedCubeStarConesSNF_pow2_gt_d_plus_2

open FoldedCubeStarConesSNF

theorem solution (a d m : Nat) (ha : 1 ≤ a) (hd : 3 ≤ d) (hm : 2 ≤ m) :
    let u0 := 2 ^ d * ((d + 1) * (m + 1) + 2)
    2 * (a - 1) * ((d + 3) * (d + 3)) < (3 * a - 4) * u0 + 2 * (a - 1) * m ∨ a = 1 := by
  intro u0
  rcases Nat.eq_or_lt_of_le ha with rfl | ha2
  · right; rfl
  · left
    have hpow : 8 ≤ 2 ^ d := pow2_ge_8 d hd
    have hgt : d + 2 < 2 ^ d := pow2_gt_d_plus_2 d hd
    have hu : (d + 3) * (d + 3) < u0 := by
      dsimp [u0]
      have h1 : (d + 3) * (d + 3) ≤ 2 ^ d * (d + 3) := Nat.mul_le_mul_right (d + 3) (by omega)
      have h2 : d + 3 < (d + 1) * (m + 1) + 2 := by
        have : (d + 1) * 3 ≤ (d + 1) * (m + 1) := Nat.mul_le_mul_left (d + 1) (by omega)
        omega
      have h3 : 2 ^ d * (d + 3) < 2 ^ d * ((d + 1) * (m + 1) + 2) := Nat.mul_lt_mul_of_pos_left h2 (by omega)
      omega
    have h3 : 2 * (a - 1) ≤ 3 * a - 4 := by omega
    have h4 : 2 * (a - 1) * ((d + 3) * (d + 3)) < 2 * (a - 1) * u0 :=
      Nat.mul_lt_mul_of_pos_left hu (by omega)
    have h5 : 2 * (a - 1) * u0 ≤ (3 * a - 4) * u0 := Nat.mul_le_mul_right u0 h3
    omega
