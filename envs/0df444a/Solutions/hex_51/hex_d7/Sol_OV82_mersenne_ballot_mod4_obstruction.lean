-- Prove2me | solution 1 for OV82.mersenne_ballot_mod4_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:45:39.311402+00:00
-- url     : https://prove2.me/submissions/e68797ce-b3fa-4925-997a-0f9748c4e68a

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_0c.hex_b6.Thm_OV82_binom_pow2_sub_one_odd
import Theorems.hex_29.hex_2b.Thm_OV82_sumRange_mod2_congr

open OV82

theorem solution (a : Nat) (ha : a ≥ 2) (g : Nat → Int)
    (hbal : ballotSum (2 ^ (a - 1) - 1) g = 0) :
    (2 * sumRange g (2 ^ (a - 1) - 1)) % 4 = 0 := by
  have hpow_ge2 : 2 ≤ 2 ^ (a - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2m : 2 * (2 ^ (a - 1) - 1) = 2 ^ a - 2 := by
    have ha1 : a = (a - 1) + 1 := by omega
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      calc 2 ^ a = 2 ^ ((a - 1) + 1) := by rw [← ha1]
        _ = 2 ^ (a - 1) * 2 := Nat.pow_succ 2 (a - 1)
        _ = 2 * 2 ^ (a - 1) := Nat.mul_comm _ _
    omega
  unfold ballotSum at hbal
  let m := 2 ^ (a - 1) - 1
  let term : Nat → Int := fun k =>
    if k == 0 then 0
    else altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) * g k
  have hmod : (g 0 + sumRange term m) % 2 = sumRange g m % 2 := by
    let g_tail : Nat → Int := fun k => if k == 0 then 0 else g k
    have hsplit : ∀ r, sumRange g r = g 0 + sumRange g_tail r := by
      intro r
      induction r with
      | zero => simp [sumRange, g_tail]
      | succ k ihk =>
        simp only [sumRange]
        have hgt : g_tail (k + 1) = g (k + 1) := by simp [g_tail]
        rw [hgt, ihk]; omega
    rw [hsplit m]
    have hcongr : sumRange term m % 2 = sumRange g_tail m % 2 := by
      apply sumRange_mod2_congr
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0; simp [term, g_tail]
      · have hk1 : 1 ≤ k := by omega
        have hstep : 2 ^ a - 1 = (2 ^ a - 2) + 1 := by omega
        have hodd_pas : binom (2 ^ a - 1) k % 2 = 1 :=
          binom_pow2_sub_one_odd a k (by omega)
        rw [hstep] at hodd_pas
        cases k with
        | zero => omega
        | succ k' =>
          have hpas : binom ((2 ^ a - 2) + 1) (k' + 1) =
              binom (2 ^ a - 2) k' + binom (2 ^ a - 2) (k' + 1) := rfl
          rw [hpas] at hodd_pas
          have hsub_odd : (altSign (k' + 1) * ((binom (2 * m) (k' + 1) : Int) -
                                               (binom (2 * m) k' : Int))) % 2 = 1 := by
            have h2m' : 2 * m = 2 ^ a - 2 := h2m
            rw [h2m']
            unfold altSign
            split <;> omega
          have hterm_eq : term (k' + 1) =
              (altSign (k' + 1) * ((binom (2 * m) (k' + 1) : Int) -
                                   (binom (2 * m) k' : Int))) * g (k' + 1) := by
            simp [term]
          have hgtail_eq : g_tail (k' + 1) = g (k' + 1) := by simp [g_tail]
          rw [hterm_eq, hgtail_eq]
          have hcoeff : altSign (k' + 1) * ((binom (2 * m) (k' + 1) : Int) -
                                            (binom (2 * m) k' : Int)) =
              2 * ((altSign (k' + 1) * ((binom (2 * m) (k' + 1) : Int) -
                                        (binom (2 * m) k' : Int))) / 2) + 1 := by
            omega
          rw [hcoeff, Int.add_mul, Int.one_mul, Int.mul_assoc]
          omega
    omega
  change g 0 + sumRange term m = 0 at hbal
  rw [hbal] at hmod
  change (2 * sumRange g m) % 4 = 0
  omega
