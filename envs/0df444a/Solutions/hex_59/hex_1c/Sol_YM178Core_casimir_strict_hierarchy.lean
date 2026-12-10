-- Prove2me | solution 1 for YM178Core.casimir_strict_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:36:02.342191+00:00
-- url     : https://prove2.me/submissions/2d3e6a69-4254-4a92-8ba1-c446ea01c921

import Theorems.hex_44.hex_ad.Thm_YM178Core_mul_assoc_z

open YM178Core

theorem solution (k : Nat) :
    ((k + 6) * (k + 6) - 1 < 2 * (k + 7) * (k + 4))
    ∧ (2 * (k + 7) * (k + 4) < 3 * (k + 7) * (k + 3)) := by
  constructor
  · have hlt1 : (k + 6) * (k + 6) - 1 < (k + 6) * (k + 6) :=
      Nat.sub_lt (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (by decide : 0 < 1)
    have a1 : k + 6 ≤ k + 7 := Nat.le_succ (k + 6)
    have a2 : k + 6 ≤ 2 * (k + 4) :=
      Eq.subst (motive := fun x => k + 6 ≤ x)
        ((Nat.mul_add 2 k 4).symm.trans (congrArg (· + 8) (Nat.two_mul k).symm).symm).symm
        (Nat.add_le_add (Nat.le_add_left k k) (by decide : 6 ≤ 8))
    have hle2 : (k + 6) * (k + 6) ≤ (k + 7) * (2 * (k + 4)) := Nat.mul_le_mul a1 a2
    have hcomm : (k + 7) * (2 * (k + 4)) = 2 * (k + 7) * (k + 4) :=
      ((mul_assoc_z (k + 7) 2 (k + 4)).symm).trans (congrArg (· * (k + 4)) (Nat.mul_comm (k + 7) 2))
    exact Eq.subst (motive := fun x => (k + 6) * (k + 6) - 1 < x) hcomm (Nat.lt_of_lt_of_le hlt1 hle2)
  · have hlt0 : 2 * k + 8 < 3 * k + 9 :=
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right k (by decide : 2 ≤ 3)) (by decide : 8 < 9)
    have hlt : 2 * (k + 4) < 3 * (k + 3) :=
      Eq.subst (motive := fun x => 2 * (k + 4) < x) (Nat.mul_add 3 k 3).symm
        (Eq.subst (motive := fun x => x < 3 * k + 9) (Nat.mul_add 2 k 4).symm hlt0)
    have hm : (k + 7) * (2 * (k + 4)) < (k + 7) * (3 * (k + 3)) :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos (k + 6))
    have hL : (k + 7) * (2 * (k + 4)) = 2 * (k + 7) * (k + 4) :=
      ((mul_assoc_z (k + 7) 2 (k + 4)).symm).trans (congrArg (· * (k + 4)) (Nat.mul_comm (k + 7) 2))
    have hR : (k + 7) * (3 * (k + 3)) = 3 * (k + 7) * (k + 3) :=
      ((mul_assoc_z (k + 7) 3 (k + 3)).symm).trans (congrArg (· * (k + 3)) (Nat.mul_comm (k + 7) 3))
    exact Eq.subst (motive := fun x => 2 * (k + 7) * (k + 4) < x) hR
      (Eq.subst (motive := fun x => x < (k + 7) * (3 * (k + 3))) hL hm)
