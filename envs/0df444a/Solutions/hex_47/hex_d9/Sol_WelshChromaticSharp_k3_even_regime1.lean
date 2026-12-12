-- Prove2me | solution 1 for WelshChromaticSharp.k3_even_regime1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:07:56.655529+00:00
-- url     : https://prove2.me/submissions/f1919567-d697-457f-b7d4-7b25a2dbcd4f

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_e9.hex_af.Thm_WelshChromaticSharp_k3_int_pow_two
import Theorems.hex_ba.hex_8d.Thm_WelshChromaticSharp_k3_nat_add_sq
import Theorems.hex_7e.hex_e8.Thm_WelshChromaticSharp_k3_pow_le_pow_left
import Theorems.hex_9f.hex_21.Thm_WelshChromaticSharp_k3_pow_mono_exp_ge1
import Theorems.hex_fd.hex_b4.Thm_WelshChromaticSharp_nat_four_prod_le_sq
import Theorems.hex_9f.hex_9d.Thm_WelshChromaticSharp_neg_pow_even_int

open WelshChromaticSharp

theorem solution (k a b : Nat) (hk : 2 ≤ k) (hb : 0 < b) (hab : a ≤ b) :
    K3mRedMinus (2 * k) a b * K3mRedPlus (2 * k) a b < K3mRed0 (2 * k) a b ^ 2 := by
  let m : Nat := 2 * k
  have hm_def : m = 2 * k := rfl
  let d : Nat := b - a
  have hba : (a : Int) - (b : Int) = -((d : Int)) := by omega
  have hb2a : (a : Int) - 2 * (b : Int) = -(((b + d : Nat) : Int)) := by omega
  have hdm : ((a : Int) - (b : Int)) ^ m = ((d ^ m : Nat) : Int) := by
    rw [hba, hm_def, neg_pow_even_int, Int.natCast_pow]
  have hbdm : ((a : Int) - 2 * (b : Int)) ^ m = (((b + d) ^ m : Nat) : Int) := by
    rw [hb2a, hm_def, neg_pow_even_int, Int.natCast_pow]
  have h3bd : 3 * b * d ≤ (b + d) ^ 2 := by
    have h4 := nat_four_prod_le_sq b d
    have h3 : 3 * b * d = 3 * (b * d) := Nat.mul_assoc 3 b d
    omega
  have h_dom : 3 * b * d ^ m ≤ d * (b + d) ^ m := by
    have hm_split : m = 2 + (m - 2) := by omega
    have hpow : d ^ (m - 2) ≤ (b + d) ^ (m - 2) := k3_pow_le_pow_left (Nat.le_add_left d b) (m - 2)
    have hmul := Nat.mul_le_mul h3bd hpow
    have hR : (b + d) ^ 2 * (b + d) ^ (m - 2) = (b + d) ^ m := by
      rw [← Nat.pow_add, ← hm_split]
    rw [hR] at hmul
    have hmul2 := Nat.mul_le_mul_left d hmul
    have hd2 : d * (d * d ^ (m - 2)) = d ^ m := by
      calc d * (d * d ^ (m - 2)) = (d * d) * d ^ (m - 2) := (Nat.mul_assoc _ _ _).symm
        _ = d ^ 2 * d ^ (m - 2) := by rw [Nat.pow_two]
        _ = d ^ (2 + (m - 2)) := (Nat.pow_add _ _ _).symm
        _ = d ^ m := by rw [← hm_split]
    have hL : d * (3 * b * d * d ^ (m - 2)) = 3 * b * d ^ m := by
      calc d * (3 * b * d * d ^ (m - 2)) = 3 * b * (d * (d * d ^ (m - 2))) := by ac_rfl
        _ = 3 * b * d ^ m := by rw [hd2]
    rw [hL] at hmul2
    exact hmul2
  have hMinus_ub : K3mRedMinus m a b ≤ ((b ^ 2 * a ^ (m - 1) : Nat) : Int) := by
    unfold K3mRedMinus
    rw [hdm, hbdm, hba]
    have hdom_i : ((3 * b * d ^ m : Nat) : Int) ≤ ((d * (b + d) ^ m : Nat) : Int) :=
      Int.ofNat_le.mpr h_dom
    have hneg_mul : -(d : Int) * (((b + d) ^ m : Nat) : Int) = -((d : Int) * (((b + d) ^ m : Nat) : Int)) :=
      Int.neg_mul _ _
    rw [hneg_mul]
    simp only [Int.natCast_mul, Int.natCast_pow] at hdom_i ⊢
    have h3i : ((3 : Nat) : Int) = 3 := rfl
    rw [h3i] at hdom_i
    omega
  have hPlus_pos : (0 : Int) < K3mRedPlus m a b := by
    unfold K3mRedPlus
    have h1 : (0 : Int) < (b : Int) ^ 2 * ((a : Int) + 2 * (b : Int)) ^ (m - 1) :=
      Int.mul_pos (Int.pow_pos (by omega)) (Int.pow_pos (by omega))
    have h2 : (0 : Int) ≤ 3 * (b : Int) * ((a : Int) + (b : Int)) ^ m :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
    have h3 : (0 : Int) ≤ ((a : Int) + (b : Int)) * (a : Int) ^ m :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
    omega
  have h0_pos : (0 : Int) < K3mRed0 m a b := by
    unfold K3mRed0
    rw [hdm]
    have h1 : (0 : Int) < (b : Int) ^ 2 * ((a : Int) + (b : Int)) ^ (m - 1) :=
      Int.mul_pos (Int.pow_pos (by omega)) (Int.pow_pos (by omega))
    have h2 : (0 : Int) ≤ 3 * (b : Int) * (a : Int) ^ m :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
    have h3 : (0 : Int) ≤ (a : Int) * ((d ^ m : Nat) : Int) :=
      Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    omega
  cases Int.le_total (K3mRedMinus m a b) 0 with
  | inl hneg =>
    have hprod : K3mRedMinus m a b * K3mRedPlus m a b ≤ 0 :=
      Int.mul_nonpos_of_nonpos_of_nonneg hneg (Int.le_of_lt hPlus_pos)
    have hsq : (0 : Int) < K3mRed0 m a b ^ 2 := Int.pow_pos h0_pos
    exact Int.lt_of_le_of_lt hprod hsq
  | inr _hnn =>
    have h0_lb : ((b ^ 2 * (a + b) ^ (m - 1) + 3 * b * a ^ m : Nat) : Int) ≤ K3mRed0 m a b := by
      unfold K3mRed0
      rw [hdm]
      have h3 : (0 : Int) ≤ (a : Int) * (d : Int) ^ m :=
        Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
      have h3i : ((3 : Nat) : Int) = 3 := rfl
      rw [h3i]
      omega
    have hP1 : 64 * (b ^ 4 * a ^ (m - 1) * (a + 2 * b) ^ (m - 1)) ≤
        27 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by
      have h43 : 4 * (a * (a + 2 * b)) ≤ 3 * (a + b) ^ 2 := by
        rw [k3_nat_add_sq, Nat.mul_add]
        have ha2b : a * (2 * b) = 2 * (a * b) := by ac_rfl
        rw [ha2b]
        have hsq : a * a ≤ b * b := Nat.mul_le_mul hab hab
        have hab2 : a * b ≤ b * b := Nat.mul_le_mul_right b hab
        omega
      have hpow := k3_pow_le_pow_left h43 (m - 1)
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hpow
      have h2m2 : 2 * (m - 1) = 2 * m - 2 := by omega
      rw [h2m2] at hpow
      have h64_27 : 64 * 3 ^ (m - 1) ≤ 27 * 4 ^ (m - 1) := by
        have hsplit : m - 1 = 3 + (m - 4) := by omega
        rw [hsplit, Nat.pow_add, Nat.pow_add]
        have h34 : 3 ^ (m - 4) ≤ 4 ^ (m - 4) := k3_pow_le_pow_left (by decide) (m - 4)
        have hL : 64 * (3 ^ 3 * 3 ^ (m - 4)) = (64 * 27) * 3 ^ (m - 4) := by
          have : 3 ^ 3 = 27 := rfl; rw [this, ← Nat.mul_assoc]
        have hR : 27 * (4 ^ 3 * 4 ^ (m - 4)) = (64 * 27) * 4 ^ (m - 4) := by
          have : 4 ^ 3 = 64 := rfl; rw [this, ← Nat.mul_assoc, Nat.mul_comm 27 64]
        rw [hL, hR]; exact Nat.mul_le_mul_left _ h34
      have h4pos : 0 < 4 ^ (m - 1) := Nat.pow_pos (by decide)
      have hcancel : 64 * (a ^ (m - 1) * (a + 2 * b) ^ (m - 1)) ≤ 27 * (a + b) ^ (2 * m - 2) := by
        apply Nat.le_of_mul_le_mul_left _ h4pos
        calc 4 ^ (m - 1) * (64 * (a ^ (m - 1) * (a + 2 * b) ^ (m - 1)))
            = 64 * (4 ^ (m - 1) * (a ^ (m - 1) * (a + 2 * b) ^ (m - 1))) := by ac_rfl
          _ ≤ 64 * (3 ^ (m - 1) * (a + b) ^ (2 * m - 2)) := Nat.mul_le_mul_left 64 hpow
          _ = (64 * 3 ^ (m - 1)) * (a + b) ^ (2 * m - 2) := (Nat.mul_assoc _ _ _).symm
          _ ≤ (27 * 4 ^ (m - 1)) * (a + b) ^ (2 * m - 2) := Nat.mul_le_mul_right _ h64_27
          _ = 4 ^ (m - 1) * (27 * (a + b) ^ (2 * m - 2)) := by ac_rfl
      have hmulb := Nat.mul_le_mul_left (b ^ 4) hcancel
      calc 64 * (b ^ 4 * a ^ (m - 1) * (a + 2 * b) ^ (m - 1))
          = b ^ 4 * (64 * (a ^ (m - 1) * (a + 2 * b) ^ (m - 1))) := by ac_rfl
        _ ≤ b ^ 4 * (27 * (a + b) ^ (2 * m - 2)) := hmulb
        _ = 27 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by ac_rfl
    have hP2 : 64 * (3 * b ^ 3 * a ^ (m - 1) * (a + b) ^ m) ≤
        64 * (6 * b ^ 3 * a ^ m * (a + b) ^ (m - 1)) + 12 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by
      have hdecomp : (a + b) ^ m = (a + b) ^ (m - 1) * (2 * a + d) := by
        have h1 : m = (m - 1) + 1 := by omega
        have h2 : a + b = 2 * a + d := by omega
        calc (a + b) ^ m = (a + b) ^ ((m - 1) + 1) := by rw [← h1]
          _ = (a + b) ^ (m - 1) * (a + b) := Nat.pow_succ _ _
          _ = (a + b) ^ (m - 1) * (2 * a + d) := by rw [h2]
      have hmid : 192 * b ^ 3 * d * a ^ (m - 1) * (a + b) ^ (m - 1) ≤
          12 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by
        have h4ad : 4 * (a * d) ≤ b ^ 2 := by
          have hb_eq : b = a + d := by omega
          rw [hb_eq]; exact nat_four_prod_le_sq a d
        have h2a : 2 * a ≤ a + b := by omega
        have h2a_pow := k3_pow_le_pow_left h2a (m - 2)
        rw [Nat.mul_pow] at h2a_pow
        have h4_le : 4 ≤ 2 ^ (m - 2) := k3_pow_mono_exp_ge1 (x := 2) (by decide) (show 2 ≤ m - 2 by omega)
        have h4a_pow : 4 * a ^ (m - 2) ≤ (a + b) ^ (m - 2) :=
          Nat.le_trans (Nat.mul_le_mul_right _ h4_le) h2a_pow
        have hstep1 : 16 * (d * a ^ (m - 1)) ≤ b ^ 2 * (a + b) ^ (m - 2) := by
          have hm1 : m - 1 = (m - 2) + 1 := by omega
          have ham : d * a ^ (m - 1) = (a * d) * a ^ (m - 2) := by
            rw [hm1, Nat.pow_succ]; ac_rfl
          rw [ham]
          calc 16 * (a * d * a ^ (m - 2))
              = (4 * 4) * (a * d * a ^ (m - 2)) := rfl
            _ = (4 * (a * d)) * (4 * a ^ (m - 2)) := by ac_rfl
            _ ≤ b ^ 2 * (a + b) ^ (m - 2) := Nat.mul_le_mul h4ad h4a_pow
        have hstep2 := Nat.mul_le_mul_left (12 * b ^ 3 * (a + b) ^ (m - 1)) hstep1
        have hL : 12 * b ^ 3 * (a + b) ^ (m - 1) * (16 * (d * a ^ (m - 1))) =
            192 * b ^ 3 * d * a ^ (m - 1) * (a + b) ^ (m - 1) := by
          calc _ = (12 * 16) * b ^ 3 * d * a ^ (m - 1) * (a + b) ^ (m - 1) := by ac_rfl
            _ = _ := rfl
        have hb_le : b ≤ a + b := Nat.le_add_left b a
        have hpow_comb : (a + b) ^ (m - 1) * (a + b) ^ (m - 2) * (a + b) = (a + b) ^ (2 * m - 2) := by
          rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
        have hb5 : b ^ 3 * b ^ 2 = b ^ 4 * b := by rw [← Nat.pow_add, ← Nat.pow_succ]
        have hR : 12 * b ^ 3 * (a + b) ^ (m - 1) * (b ^ 2 * (a + b) ^ (m - 2)) ≤
            12 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by
          calc 12 * b ^ 3 * (a + b) ^ (m - 1) * (b ^ 2 * (a + b) ^ (m - 2))
              = 12 * (b ^ 3 * b ^ 2) * ((a + b) ^ (m - 1) * (a + b) ^ (m - 2)) := by ac_rfl
            _ = 12 * (b ^ 4 * b) * ((a + b) ^ (m - 1) * (a + b) ^ (m - 2)) := by rw [hb5]
            _ = 12 * b ^ 4 * ((a + b) ^ (m - 1) * (a + b) ^ (m - 2) * b) := by ac_rfl
            _ ≤ 12 * b ^ 4 * ((a + b) ^ (m - 1) * (a + b) ^ (m - 2) * (a + b)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb_le)
            _ = 12 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by rw [hpow_comb, Nat.mul_assoc]
        rw [hL] at hstep2
        exact Nat.le_trans hstep2 hR
      have ham : a ^ (m - 1) * a = a ^ m := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv => rhs; rw [hm1, Nat.pow_succ]
      have hLHS_eq : 64 * (3 * b ^ 3 * a ^ (m - 1) * (a + b) ^ m) =
          64 * (6 * b ^ 3 * a ^ m * (a + b) ^ (m - 1)) +
          192 * b ^ 3 * d * a ^ (m - 1) * (a + b) ^ (m - 1) := by
        rw [hdecomp, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have ht1 : 64 * (3 * b ^ 3 * a ^ (m - 1) * ((a + b) ^ (m - 1) * (2 * a))) =
            64 * (6 * b ^ 3 * a ^ m * (a + b) ^ (m - 1)) := by
          have h23 : 3 * 2 = 6 := rfl
          calc _ = 64 * ((3 * 2) * b ^ 3 * (a ^ (m - 1) * a) * (a + b) ^ (m - 1)) := by ac_rfl
            _ = 64 * (6 * b ^ 3 * (a ^ (m - 1) * a) * (a + b) ^ (m - 1)) := by rw [h23]
            _ = _ := by rw [ham]
        have ht2 : 64 * (3 * b ^ 3 * a ^ (m - 1) * ((a + b) ^ (m - 1) * d)) =
            192 * b ^ 3 * d * a ^ (m - 1) * (a + b) ^ (m - 1) := by
          have h643 : 64 * 3 = 192 := rfl
          calc _ = (64 * 3) * b ^ 3 * d * a ^ (m - 1) * (a + b) ^ (m - 1) := by ac_rfl
            _ = _ := by rw [h643]
        rw [ht1, ht2]
      rw [hLHS_eq]
      exact Nat.add_le_add_left hmid _
    have hP3 : 64 * (b ^ 2 * a ^ (2 * m - 1) * (a + b)) ≤
        2 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by
      have h2a : 2 * a ≤ a + b := by omega
      have hpow := k3_pow_le_pow_left h2a (2 * m - 1)
      rw [Nat.mul_pow] at hpow
      have h128 : 128 ≤ 2 ^ (2 * m - 1) := k3_pow_mono_exp_ge1 (x := 2) (by decide) (show 7 ≤ 2 * m - 1 by omega)
      have h128a : 128 * a ^ (2 * m - 1) ≤ (a + b) ^ (2 * m - 1) :=
        Nat.le_trans (Nat.mul_le_mul_right _ h128) hpow
      have hab2 : (a + b) ^ 2 ≤ 4 * b ^ 2 := by
        have h2 := k3_pow_le_pow_left (show a + b ≤ 2 * b by omega) 2
        rw [Nat.mul_pow] at h2; exact h2
      have hpow_comb : (a + b) ^ (2 * m - 1) * (a + b) = (a + b) ^ (2 * m - 2) * (a + b) ^ 2 := by
        rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
      have hmul := Nat.mul_le_mul_right (a + b) h128a
      rw [hpow_comb] at hmul
      have hb4 : b ^ 2 * b ^ 2 = b ^ 4 := (Nat.pow_add b 2 2).symm
      have hstep : 128 * (b ^ 2 * a ^ (2 * m - 1) * (a + b)) ≤
          4 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by
        calc 128 * (b ^ 2 * a ^ (2 * m - 1) * (a + b))
            = b ^ 2 * (128 * a ^ (2 * m - 1) * (a + b)) := by ac_rfl
          _ ≤ b ^ 2 * ((a + b) ^ (2 * m - 2) * (a + b) ^ 2) := Nat.mul_le_mul_left _ hmul
          _ ≤ b ^ 2 * ((a + b) ^ (2 * m - 2) * (4 * b ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hab2)
          _ = 4 * ((b ^ 2 * b ^ 2) * (a + b) ^ (2 * m - 2)) := by ac_rfl
          _ = 4 * (b ^ 4 * (a + b) ^ (2 * m - 2)) := by rw [hb4]
      omega
    have hmain_nat : b ^ 2 * a ^ (m - 1) *
        (b ^ 2 * (a + 2 * b) ^ (m - 1) + 3 * b * (a + b) ^ m + (a + b) * a ^ m) <
        (b ^ 2 * (a + b) ^ (m - 1) + 3 * b * a ^ m) ^ 2 := by
      have hpos : 0 < b ^ 4 * (a + b) ^ (2 * m - 2) :=
        Nat.mul_pos (Nat.pow_pos (n := 4) hb) (Nat.pow_pos (by omega))
      have ha_pow : a ^ (m - 1) * a ^ m = a ^ (2 * m - 1) := by
        rw [← Nat.pow_add]; have : (m - 1) + m = 2 * m - 1 := (by omega); rw [this]
      have hb4 : b ^ 2 * b ^ 2 = b ^ 4 := (Nat.pow_add b 2 2).symm
      have hb3 : b ^ 2 * b = b ^ 3 := (Nat.pow_succ b 2).symm
      have hLHS : 64 * (b ^ 2 * a ^ (m - 1) *
          (b ^ 2 * (a + 2 * b) ^ (m - 1) + 3 * b * (a + b) ^ m + (a + b) * a ^ m)) =
          64 * (b ^ 4 * a ^ (m - 1) * (a + 2 * b) ^ (m - 1)) +
          64 * (3 * b ^ 3 * a ^ (m - 1) * (a + b) ^ m) +
          64 * (b ^ 2 * a ^ (2 * m - 1) * (a + b)) := by
        rw [Nat.mul_add (b ^ 2 * a ^ (m - 1)), Nat.mul_add (b ^ 2 * a ^ (m - 1)),
            Nat.mul_add 64, Nat.mul_add 64]
        have ht1 : 64 * (b ^ 2 * a ^ (m - 1) * (b ^ 2 * (a + 2 * b) ^ (m - 1))) =
            64 * (b ^ 4 * a ^ (m - 1) * (a + 2 * b) ^ (m - 1)) := by
          calc _ = 64 * ((b ^ 2 * b ^ 2) * a ^ (m - 1) * (a + 2 * b) ^ (m - 1)) := by ac_rfl
            _ = _ := by rw [hb4]
        have ht2 : 64 * (b ^ 2 * a ^ (m - 1) * (3 * b * (a + b) ^ m)) =
            64 * (3 * b ^ 3 * a ^ (m - 1) * (a + b) ^ m) := by
          calc _ = 64 * (3 * (b ^ 2 * b) * a ^ (m - 1) * (a + b) ^ m) := by ac_rfl
            _ = _ := by rw [hb3]
        have ht3 : 64 * (b ^ 2 * a ^ (m - 1) * ((a + b) * a ^ m)) =
            64 * (b ^ 2 * a ^ (2 * m - 1) * (a + b)) := by
          calc _ = 64 * (b ^ 2 * (a ^ (m - 1) * a ^ m) * (a + b)) := by ac_rfl
            _ = _ := by rw [ha_pow]
        rw [ht1, ht2, ht3]
      have hRHS_lb : 64 * (b ^ 4 * (a + b) ^ (2 * m - 2)) +
          64 * (6 * b ^ 3 * a ^ m * (a + b) ^ (m - 1)) ≤
          64 * (b ^ 2 * (a + b) ^ (m - 1) + 3 * b * a ^ m) ^ 2 := by
        rw [k3_nat_add_sq]
        have h2m2 : (a + b) ^ (m - 1) * (a + b) ^ (m - 1) = (a + b) ^ (2 * m - 2) := by
          rw [← Nat.pow_add]; have : (m - 1) + (m - 1) = 2 * m - 2 := (by omega); rw [this]
        have ht1 : b ^ 2 * (a + b) ^ (m - 1) * (b ^ 2 * (a + b) ^ (m - 1)) =
            b ^ 4 * (a + b) ^ (2 * m - 2) := by
          calc _ = (b ^ 2 * b ^ 2) * ((a + b) ^ (m - 1) * (a + b) ^ (m - 1)) := by ac_rfl
            _ = _ := by rw [hb4, h2m2]
        have ht2 : 2 * (b ^ 2 * (a + b) ^ (m - 1) * (3 * b * a ^ m)) =
            6 * b ^ 3 * a ^ m * (a + b) ^ (m - 1) := by
          have h23 : 2 * 3 = 6 := rfl
          calc _ = (2 * 3) * (b ^ 2 * b) * a ^ m * (a + b) ^ (m - 1) := by ac_rfl
            _ = 6 * (b ^ 2 * b) * a ^ m * (a + b) ^ (m - 1) := by rw [h23]
            _ = _ := by rw [hb3]
        rw [ht1, ht2]
        omega
      omega
    have hmain_int : ((b ^ 2 * a ^ (m - 1) : Nat) : Int) * K3mRedPlus m a b <
        ((b ^ 2 * (a + b) ^ (m - 1) + 3 * b * a ^ m : Nat) : Int) ^ 2 := by
      have hm := Int.ofNat_lt.mpr hmain_nat
      unfold K3mRedPlus
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow] at hm ⊢
      have h2i : ((2 : Nat) : Int) = 2 := rfl
      have h3i : ((3 : Nat) : Int) = 3 := rfl
      rw [h2i, h3i] at hm
      exact hm
    have hstepA : K3mRedMinus m a b * K3mRedPlus m a b ≤
        ((b ^ 2 * a ^ (m - 1) : Nat) : Int) * K3mRedPlus m a b :=
      Int.mul_le_mul_of_nonneg_right hMinus_ub (Int.le_of_lt hPlus_pos)
    have hstepB : ((b ^ 2 * (a + b) ^ (m - 1) + 3 * b * a ^ m : Nat) : Int) ^ 2 ≤
        K3mRed0 m a b ^ 2 := by
      rw [k3_int_pow_two, k3_int_pow_two]
      exact Int.mul_le_mul h0_lb h0_lb (Int.natCast_nonneg _) (Int.le_of_lt h0_pos)
    exact Int.lt_of_le_of_lt hstepA (Int.lt_of_lt_of_le hmain_int hstepB)
