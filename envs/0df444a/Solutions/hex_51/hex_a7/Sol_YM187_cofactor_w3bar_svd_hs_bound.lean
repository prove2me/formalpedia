-- Prove2me | solution 1 for YM187.cofactor_w3bar_svd_hs_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:32:15.513134+00:00
-- url     : https://prove2.me/submissions/e4eeeadd-df2b-425c-a90a-69cfda63db00

import Theorems.hex_ee.hex_1b.Thm_YM187_nat_le_two_mul

open YM187

theorem solution (b1 b2 b3 : Nat) :
    let B2 := b1 * b1 + b2 * b2 + b3 * b3
    2 * (b2 * b2 + b3 * b3) ≤ 2 * B2 ∧
    2 * (b1 * b1 + b3 * b3) ≤ 2 * B2 ∧
    2 * (b1 * b1 + b2 * b2) ≤ 2 * B2 ∧
    b1 * b1 ≤ 2 * B2 ∧
    b2 * b2 ≤ 2 * B2 ∧
    b3 * b3 ≤ 2 * B2 ∧
    (2 < 4) := by
  dsimp only
  have h23 : b2 * b2 + b3 * b3 ≤ b1 * b1 + b2 * b2 + b3 * b3 := by
    have ha : b2 * b2 + b3 * b3 ≤ b1 * b1 + (b2 * b2 + b3 * b3) := Nat.le_add_left _ _
    exact Nat.le_trans ha (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
  have h13 : b1 * b1 + b3 * b3 ≤ b1 * b1 + b2 * b2 + b3 * b3 :=
    Nat.add_le_add_right (Nat.le_add_right (b1 * b1) (b2 * b2)) (b3 * b3)
  have h12 : b1 * b1 + b2 * b2 ≤ b1 * b1 + b2 * b2 + b3 * b3 :=
    Nat.le_add_right _ _
  have h1 : b1 * b1 ≤ b1 * b1 + b2 * b2 + b3 * b3 :=
    Nat.le_trans (Nat.le_add_right (b1 * b1) (b2 * b2)) h12
  have h2 : b2 * b2 ≤ b1 * b1 + b2 * b2 + b3 * b3 :=
    Nat.le_trans (Nat.le_add_left (b2 * b2) (b1 * b1)) h12
  have h3 : b3 * b3 ≤ b1 * b1 + b2 * b2 + b3 * b3 :=
    Nat.le_add_left _ _
  refine ⟨Nat.mul_le_mul_left 2 h23,
          Nat.mul_le_mul_left 2 h13,
          Nat.mul_le_mul_left 2 h12,
          Nat.le_trans h1 (nat_le_two_mul _),
          Nat.le_trans h2 (nat_le_two_mul _),
          Nat.le_trans h3 (nat_le_two_mul _),
          by decide⟩
