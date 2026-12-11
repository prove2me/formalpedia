-- Prove2me | solution 1 for HypercubeStarConesSNF.hyp_star_bd_cart_eps0_no_root
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:21:13.284128+00:00
-- url     : https://prove2.me/submissions/43491629-27dd-4c1c-9f2d-28f104603ceb

import Theorems.hex_5a.hex_1c.Thm_HypercubeStarConesSNF_hyp_star_two_sq_lt_pow2_3d

open HypercubeStarConesSNF

theorem solution (a d m : Nat) (_ha : 1 ≤ a) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    let u := 2 ^ d * (d * (m + 1) + 2)
    let w := (d + 2) * (d + 2)
    (a = 1 → u ≠ 0) ∧ (2 ≤ a → 2 * (a - 1) * w < (3 * a - 4) * u) := by
  intro u w
  have hu_pos : 0 < u := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  constructor
  · intro _; exact Nat.ne_of_gt hu_pos
  · intro ha2
    have hu_gt_w : w < u := by
      if hd2 : d = 2 then
        subst hd2
        have h4 : 2 ^ 2 = 4 := rfl
        have h16 : (2 + 2) * (2 + 2) = 16 := rfl
        dsimp only [u, w]
        rw [h4, h16]
        omega
      else
        have hd3 : 3 ≤ d := by omega
        have h3 := hyp_star_two_sq_lt_pow2_3d d hd3
        have hu_min : 2 ^ d * (3 * d + 2) ≤ u := by
          apply Nat.mul_le_mul_left
          have hdm : d * 3 ≤ d * (m + 1) := Nat.mul_le_mul_left d (by omega)
          omega
        omega
    have hmul1 : 2 * (a - 1) * w < 2 * (a - 1) * u :=
      Nat.mul_lt_mul_of_pos_left hu_gt_w (by omega)
    have hmul2 : 2 * (a - 1) * u ≤ (3 * a - 4) * u :=
      Nat.mul_le_mul_right u (by omega)
    omega
