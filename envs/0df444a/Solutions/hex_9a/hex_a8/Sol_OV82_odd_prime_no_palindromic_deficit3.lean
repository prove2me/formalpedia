-- Prove2me | solution 1 for OV82.odd_prime_no_palindromic_deficit3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:47:46.704205+00:00
-- url     : https://prove2.me/submissions/cc2bdfca-495d-46d8-a5c9-b7e60cab94cb

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_b2.hex_a8.Thm_OV82_altSign_mul_self
import Theorems.hex_1a.hex_e6.Thm_OV82_altSign_succ
import Theorems.hex_30.hex_6c.Thm_OV82_binom_prime_sub_one_mod
import Theorems.hex_3d.hex_de.Thm_OV82_sumRange_bool_bounds
import Theorems.hex_c0.hex_f7.Thm_OV82_sumRange_bool_eq_full
import Theorems.hex_b0.hex_51.Thm_OV82_sumRange_bool_eq_zero
import Theorems.hex_24.hex_b3.Thm_OV82_sumRange_dvd_int

open OV82

theorem solution (m : Nat) (hp : IsPrime (2 * m + 1))
    (g : Nat → Int) (hbool : ∀ k, k ≤ m → g k = 0 ∨ g k = 1)
    (hbal : ballotSum m g = 0) :
    (∀ k, k ≤ m → g k = 0) ∨ (∀ k, k ≤ m → g k = 1) := by
  let p := 2 * m + 1
  have hp_sub : p - 1 = 2 * m := by omega
  let diffTerm : Nat → Int := fun k =>
    if k == 0 then 0
    else (altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) - 2) * g k
  have hdiff_dvd : (p : Int) ∣ sumRange diffTerm m := by
    apply sumRange_dvd_int
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0; simp [diffTerm]
    · have hk1 : 1 ≤ k := by omega
      have h1 := binom_prime_sub_one_mod p hp k (by omega)
      have h2 := binom_prime_sub_one_mod p hp (k - 1) (by omega)
      rw [hp_sub] at h1 h2
      have hcomb : altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) - 2 =
          altSign k * (((binom (2 * m) k : Int) - altSign k) -
                       ((binom (2 * m) (k - 1) : Int) - altSign (k - 1))) := by
        have hkm1 : k = (k - 1) + 1 := by omega
        have hsign_opp : altSign k * altSign (k - 1) = -1 := by
          calc altSign k * altSign (k - 1)
              = altSign ((k - 1) + 1) * altSign (k - 1) := by rw [← hkm1]
            _ = (-altSign (k - 1)) * altSign (k - 1) := by rw [altSign_succ]
            _ = -(altSign (k - 1) * altSign (k - 1)) := Int.neg_mul _ _
            _ = -1 := by rw [altSign_mul_self]
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub, altSign_mul_self, hsign_opp]
        omega
      have hdvd_coeff : (p : Int) ∣
          (altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) - 2) := by
        rw [hcomb]
        exact Int.dvd_mul_of_dvd_right (Int.dvd_sub h1 h2)
      have hdt : diffTerm k =
          (altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) - 2) * g k := by
        simp [diffTerm, hk0]
      rw [hdt]
      exact Int.dvd_mul_of_dvd_left hdvd_coeff
  have hdecomp : ballotSum m g - (2 * sumRange g m - g 0) = sumRange diffTerm m := by
    unfold ballotSum
    have haux : ∀ r,
        sumRange (fun k => if k == 0 then 0
          else altSign k * ((binom (2 * m) k : Int) - (binom (2 * m) (k - 1) : Int)) * g k) r -
        (2 * sumRange g r - 2 * g 0) = sumRange diffTerm r := by
      intro r
      induction r with
      | zero => simp [sumRange, diffTerm]
      | succ r ihr =>
        simp only [sumRange]
        have hdt1 : diffTerm (r + 1) =
            (altSign (r + 1) * ((binom (2 * m) (r + 1) : Int) - (binom (2 * m) r : Int)) - 2) * g (r + 1) := by
          simp [diffTerm]
        have hsub : (altSign (r + 1) * ((binom (2 * m) (r + 1) : Int) - (binom (2 * m) r : Int)) - 2) * g (r + 1) =
            altSign (r + 1) * ((binom (2 * m) (r + 1) : Int) - (binom (2 * m) r : Int)) * g (r + 1) - 2 * g (r + 1) :=
          Int.sub_mul _ _ _
        have hr1 : r + 1 - 1 = r := by omega
        have hite : (if (r + 1 == 0) = true then (0 : Int) else
            altSign (r + 1) * ((binom (2 * m) (r + 1) : Int) - (binom (2 * m) (r + 1 - 1) : Int)) * g (r + 1)) =
            altSign (r + 1) * ((binom (2 * m) (r + 1) : Int) - (binom (2 * m) r : Int)) * g (r + 1) := by
          simp [hr1]
        rw [hdt1, hite, hsub]
        omega
    have hm_aux := haux m
    omega
  rw [hbal] at hdecomp
  have hdvd_target : (p : Int) ∣ (2 * sumRange g m - g 0) := by
    have hneg : (p : Int) ∣ (-(2 * sumRange g m - g 0)) := by
      have : -(2 * sumRange g m - g 0) = sumRange diffTerm m := by omega
      rw [this]; exact hdiff_dvd
    exact Int.dvd_neg.mp hneg
  have ⟨hlo, hhi⟩ := sumRange_bool_bounds g m hbool
  rcases hbool 0 (Nat.zero_le m) with hg0 | hg0
  · left
    rw [hg0, Int.sub_zero] at hdvd_target
    have hsum_le : sumRange g m ≤ (m : Int) := by
      have haux : ∀ r, (∀ k, k ≤ r → g k = 0 ∨ g k = 1) → g 0 = 0 → sumRange g r ≤ (r : Int) := by
        intro r hr hg0'
        induction r with
        | zero => simp [sumRange, hg0']
        | succ r ihr =>
          simp only [sumRange]
          have h1 := ihr (fun k hk => hr k (by omega))
          rcases hr (r + 1) (Nat.le_refl _) with h | h <;> omega
      exact haux m hbool hg0
    rcases hdvd_target with ⟨q, hq⟩
    have hq0 : q = 0 := by
      by_cases hq_pos : q ≥ 1
      · have : (p : Int) * 1 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hq_pos (by omega)
        omega
      · by_cases hq_neg : q ≤ -1
        · have : (p : Int) * q ≤ (p : Int) * (-1) := Int.mul_le_mul_of_nonneg_left hq_neg (by omega)
          omega
        · omega
    subst hq0
    have hsum0 : sumRange g m = 0 := by omega
    exact sumRange_bool_eq_zero g m hbool hsum0
  · right
    rw [hg0] at hdvd_target
    have hsum_ge1 : 1 ≤ sumRange g m := by
      have haux : ∀ r, (∀ k, k ≤ r → g k = 0 ∨ g k = 1) → g 0 = 1 → 1 ≤ sumRange g r := by
        intro r hr hg0'
        induction r with
        | zero => simp [sumRange, hg0']
        | succ r ihr =>
          simp only [sumRange]
          have h1 := ihr (fun k hk => hr k (by omega))
          rcases hr (r + 1) (Nat.le_refl _) with h | h <;> omega
      exact haux m hbool hg0
    rcases hdvd_target with ⟨q, hq⟩
    have hq1 : q = 1 := by
      by_cases hq_ge2 : q ≥ 2
      · have : (p : Int) * 2 ≤ (p : Int) * q := Int.mul_le_mul_of_nonneg_left hq_ge2 (by omega)
        omega
      · by_cases hq_le0 : q ≤ 0
        · have : (p : Int) * q ≤ (p : Int) * 0 := Int.mul_le_mul_of_nonneg_left hq_le0 (by omega)
          omega
        · omega
    subst hq1
    have hsum_full : sumRange g m = (m : Int) + 1 := by omega
    exact sumRange_bool_eq_full g m hbool hsum_full
