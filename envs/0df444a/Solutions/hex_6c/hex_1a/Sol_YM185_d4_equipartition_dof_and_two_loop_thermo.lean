-- Prove2me | solution 1 for YM185.d4_equipartition_dof_and_two_loop_thermo
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:50:32.570077+00:00
-- url     : https://prove2.me/submissions/f0315b24-0fe9-453b-92b4-59607641658e

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_e9.hex_0d.Thm_YM185_nat_add_ac4
import Theorems.hex_b4.hex_75.Thm_YM185_nat_add_mul_c
import Theorems.hex_97.hex_11.Thm_YM185_nat_mul_assoc_c

open YM185

theorem solution
    (V : Nat)
    (hV : 1 ≤ V)
    (tNA sNA fNA tAb sAb fAb : Z)
    (N : Nat)
    (h_na : 64 * tNA.p + 6 * sNA.m + fNA.m = fNA.p + 64 * tNA.m + 6 * sNA.p)
    (h_ab : 64 * tAb.p + 6 * sAb.m + fAb.m = fAb.p + 64 * tAb.m + 6 * sAb.p) :
    ((V - 1) + 4 + (11 * V - 3) = 12 * V) ∧
    (12 - 4 = 8) ∧
    (64 * (N * N * tNA.p + tAb.p) + 6 * (N * N * sNA.m + sAb.m) + (N * N * fNA.m + fAb.m) =
     (N * N * fNA.p + fAb.p) + 64 * (N * N * tNA.m + tAb.m) + 6 * (N * N * sNA.p + sAb.p)) := by
  have hdof : (V - 1) + 4 + (11 * V - 3) = 12 * V := by
    cases V with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hV)
    | succ k =>
      have h1 : Nat.succ k - 1 = k := Nat.succ_sub_one k
      have h11 : 11 * Nat.succ k - 3 = 11 * k + 8 := by
        have p : 11 * Nat.succ k = 11 * k + 11 := Nat.mul_succ 11 k
        exact p ▸ (rfl : 11 * k + 11 - 3 = 11 * k + 8)
      have h12 : 12 * Nat.succ k = 12 * k + 12 := Nat.mul_succ 12 k
      have hsum : (k + 4) + (11 * k + 8) = (k + 11 * k) + 12 :=
        Eq.trans (Nat.add_assoc k 4 (11 * k + 8))
          (Eq.trans (congrArg (k + ·) (Nat.add_left_comm 4 (11 * k) 8))
            (Nat.add_assoc k (11 * k) 12).symm)
      have hk12 : k + 11 * k = 12 * k :=
        Eq.trans (congrArg (· + 11 * k) (Nat.one_mul k).symm) (nat_add_mul_c 1 11 k).symm
      exact Eq.trans (h1 ▸ h11 ▸ rfl) (Eq.trans hsum (Eq.trans (congrArg (· + 12) hk12) h12.symm))
  let M := N * N
  have swapM : ∀ c x : Nat, c * (M * x) = M * (c * x) := fun c x =>
    Eq.trans (nat_mul_assoc_c c M x).symm
      (Eq.trans (congrArg (· * x) (Nat.mul_comm c M)) (nat_mul_assoc_c M c x))
  have group3 : ∀ a1 b1 c1 a2 b2 c2 : Nat,
      (M * a1 + a2) + (M * b1 + b2) + (M * c1 + c2) =
      M * (a1 + b1 + c1) + (a2 + b2 + c2) := fun a1 b1 c1 a2 b2 c2 =>
    have t1 : (M * a1 + a2) + (M * b1 + b2) = M * (a1 + b1) + (a2 + b2) :=
      Eq.trans (nat_add_ac4 (M * a1) a2 (M * b1) b2)
        (congrArg (· + (a2 + b2)) (Nat.mul_add M a1 b1).symm)
    Eq.trans (congrArg (· + (M * c1 + c2)) t1)
      (Eq.trans (nat_add_ac4 (M * (a1 + b1)) (a2 + b2) (M * c1) c2)
        (congrArg (· + ((a2 + b2) + c2)) (Nat.mul_add M (a1 + b1) c1).symm))
  have hL :
      64 * (M * tNA.p + tAb.p) + 6 * (M * sNA.m + sAb.m) + (M * fNA.m + fAb.m) =
      M * (64 * tNA.p + 6 * sNA.m + fNA.m) + (64 * tAb.p + 6 * sAb.m + fAb.m) :=
    Eq.trans (congrArg (· + (M * fNA.m + fAb.m))
      (Eq.trans (congrArg (· + 6 * (M * sNA.m + sAb.m))
          (Eq.trans (Nat.mul_add 64 (M * tNA.p) tAb.p) (congrArg (· + 64 * tAb.p) (swapM 64 tNA.p))))
        (congrArg ((M * (64 * tNA.p) + 64 * tAb.p) + ·)
          (Eq.trans (Nat.mul_add 6 (M * sNA.m) sAb.m) (congrArg (· + 6 * sAb.m) (swapM 6 sNA.m))))))
      (group3 (64 * tNA.p) (6 * sNA.m) fNA.m (64 * tAb.p) (6 * sAb.m) fAb.m)
  have hR :
      (M * fNA.p + fAb.p) + 64 * (M * tNA.m + tAb.m) + 6 * (M * sNA.p + sAb.p) =
      M * (fNA.p + 64 * tNA.m + 6 * sNA.p) + (fAb.p + 64 * tAb.m + 6 * sAb.p) :=
    Eq.trans (congrArg (· + 6 * (M * sNA.p + sAb.p))
      (congrArg ((M * fNA.p + fAb.p) + ·)
        (Eq.trans (Nat.mul_add 64 (M * tNA.m) tAb.m) (congrArg (· + 64 * tAb.m) (swapM 64 tNA.m)))))
      (Eq.trans (congrArg (((M * fNA.p + fAb.p) + (M * (64 * tNA.m) + 64 * tAb.m)) + ·)
          (Eq.trans (Nat.mul_add 6 (M * sNA.p) sAb.p) (congrArg (· + 6 * sAb.p) (swapM 6 sNA.p))))
        (group3 fNA.p (64 * tNA.m) (6 * sNA.p) fAb.p (64 * tAb.m) (6 * sAb.p)))
  have hcomb := Eq.trans hL (Eq.trans (h_na ▸ h_ab ▸ rfl) hR.symm)
  exact ⟨hdof, rfl, hcomb⟩
