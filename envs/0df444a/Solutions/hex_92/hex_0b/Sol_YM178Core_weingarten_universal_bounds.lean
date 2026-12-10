-- Prove2me | solution 1 for YM178Core.weingarten_universal_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:35:45.508125+00:00
-- url     : https://prove2.me/submissions/d010f134-93fa-42b6-87ef-39d4af9cb58c

import Theorems.hex_c4.hex_ff.Thm_YM178Core_add_mul_z
import Theorems.hex_da.hex_4c.Thm_YM178Core_le_of_add_le_add_right_z
import Theorems.hex_12.hex_a9.Thm_YM178Core_sub_one_add_one

open YM178Core

theorem solution (k : Nat) :
    (3 * ((k + 2) * (k + 2) + 1) ≤ 5 * ((k + 2) * (k + 2) - 1))
    ∧ (4 * ((k + 3) * (k + 3)) + 2 ≤ 5 * ((k + 3) * (k + 3) - 1)) := by
  constructor
  · have h4 : 4 ≤ (k + 2) * (k + 2) :=
      Nat.mul_le_mul (Nat.le_add_left 2 k) (Nat.le_add_left 2 k)
    have h1 : 1 ≤ (k + 2) * (k + 2) := Nat.le_trans (by decide : 1 ≤ 4) h4
    have hm1 : (k + 2) * (k + 2) - 1 + 1 = (k + 2) * (k + 2) := sub_one_add_one _ h1
    have h5 : 5 * ((k + 2) * (k + 2) - 1) + 5 = 5 * ((k + 2) * (k + 2)) :=
      ((Nat.mul_add 5 ((k + 2) * (k + 2) - 1) 1).symm).trans (congrArg (5 * ·) hm1)
    have h8 : 8 ≤ 2 * ((k + 2) * (k + 2)) := Nat.mul_le_mul_left 2 h4
    have hle0 : 3 * ((k + 2) * (k + 2)) + 8 ≤ 3 * ((k + 2) * (k + 2)) + 2 * ((k + 2) * (k + 2)) :=
      Nat.add_le_add_left h8 (3 * ((k + 2) * (k + 2)))
    have eL : 3 * ((k + 2) * (k + 2)) + 8 = 3 * ((k + 2) * (k + 2) + 1) + 5 :=
      (Nat.add_assoc (3 * ((k + 2) * (k + 2))) 3 5).symm.trans
        (congrArg (· + 5) (Nat.mul_add 3 ((k + 2) * (k + 2)) 1).symm)
    have eR : 3 * ((k + 2) * (k + 2)) + 2 * ((k + 2) * (k + 2)) = 5 * ((k + 2) * (k + 2) - 1) + 5 :=
      ((add_mul_z 3 2 ((k + 2) * (k + 2))).symm).trans h5.symm
    have hle1 : 3 * ((k + 2) * (k + 2) + 1) + 5 ≤ 5 * ((k + 2) * (k + 2) - 1) + 5 :=
      Eq.subst (motive := fun x => 3 * ((k + 2) * (k + 2) + 1) + 5 ≤ x) eR
        (Eq.subst (motive := fun x => x ≤ 3 * ((k + 2) * (k + 2)) + 2 * ((k + 2) * (k + 2))) eL hle0)
    exact le_of_add_le_add_right_z hle1
  · have h9 : 9 ≤ (k + 3) * (k + 3) :=
      Nat.mul_le_mul (Nat.le_add_left 3 k) (Nat.le_add_left 3 k)
    have h1 : 1 ≤ (k + 3) * (k + 3) := Nat.le_trans (by decide : 1 ≤ 9) h9
    have hm1 : (k + 3) * (k + 3) - 1 + 1 = (k + 3) * (k + 3) := sub_one_add_one _ h1
    have h5 : 5 * ((k + 3) * (k + 3) - 1) + 5 = 5 * ((k + 3) * (k + 3)) :=
      ((Nat.mul_add 5 ((k + 3) * (k + 3) - 1) 1).symm).trans (congrArg (5 * ·) hm1)
    have h7 : 7 ≤ (k + 3) * (k + 3) := Nat.le_trans (by decide : 7 ≤ 9) h9
    have hle0 : 4 * ((k + 3) * (k + 3)) + 7 ≤ 4 * ((k + 3) * (k + 3)) + (k + 3) * (k + 3) :=
      Nat.add_le_add_left h7 (4 * ((k + 3) * (k + 3)))
    have eL : 4 * ((k + 3) * (k + 3)) + 7 = (4 * ((k + 3) * (k + 3)) + 2) + 5 :=
      (Nat.add_assoc (4 * ((k + 3) * (k + 3))) 2 5).symm
    have eR : 4 * ((k + 3) * (k + 3)) + (k + 3) * (k + 3) = 5 * ((k + 3) * (k + 3) - 1) + 5 :=
      ((congrArg (4 * ((k + 3) * (k + 3)) + ·) (Nat.one_mul ((k + 3) * (k + 3))).symm).trans
        (add_mul_z 4 1 ((k + 3) * (k + 3))).symm).trans h5.symm
    have hle1 : (4 * ((k + 3) * (k + 3)) + 2) + 5 ≤ 5 * ((k + 3) * (k + 3) - 1) + 5 :=
      Eq.subst (motive := fun x => (4 * ((k + 3) * (k + 3)) + 2) + 5 ≤ x) eR
        (Eq.subst (motive := fun x => x ≤ 4 * ((k + 3) * (k + 3)) + (k + 3) * (k + 3)) eL hle0)
    exact le_of_add_le_add_right_z hle1
