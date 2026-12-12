-- Prove2me | solution 1 for WelshChromaticSharp.k3_even_regime2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:08:18.78342+00:00
-- url     : https://prove2.me/submissions/504f12d7-c332-4c0e-b87d-058afdb8fb52

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T
import Theorems.hex_e9.hex_af.Thm_WelshChromaticSharp_k3_int_pow_two
import Theorems.hex_3f.hex_23.Thm_WelshChromaticSharp_k3_int_sq_nonneg
import Theorems.hex_ba.hex_8d.Thm_WelshChromaticSharp_k3_nat_add_sq
import Theorems.hex_7e.hex_e8.Thm_WelshChromaticSharp_k3_pow_le_pow_left
import Theorems.hex_9f.hex_21.Thm_WelshChromaticSharp_k3_pow_mono_exp_ge1
import Theorems.hex_fd.hex_b4.Thm_WelshChromaticSharp_nat_four_prod_le_sq
import Theorems.hex_9f.hex_9d.Thm_WelshChromaticSharp_neg_pow_even_int

open WelshChromaticSharp

theorem solution (k a b : Nat) (hk : 2 ≤ k) (hb : 0 < b)
    (hba : b ≤ a) (ha2b : a ≤ 2 * b) :
    K3mRedMinus (2 * k) a b * K3mRedPlus (2 * k) a b < K3mRed0 (2 * k) a b ^ 2 := by
  let m : Nat := 2 * k
  have hm_def : m = 2 * k := rfl
  have hm4 : 4 ≤ m := by omega
  let v : Nat := a - b
  let w : Nat := b - v
  have hv_le : v ≤ b := by omega
  have hbw : b = v + w := by omega
  have hab_int : (a : Int) - (b : Int) = (v : Int) := by omega
  have ha2b_int : (a : Int) - 2 * (b : Int) = -((w : Int)) := by omega
  have hwm : ((a : Int) - 2 * (b : Int)) ^ m = ((w ^ m : Nat) : Int) := by
    rw [ha2b_int, hm_def, neg_pow_even_int, Int.natCast_pow]
  let A0 : Nat := b ^ 2 * (v + 2 * b) ^ (m - 1)
  let Am : Nat := b ^ 2 * (v + b) ^ (m - 1)
  let Ap : Nat := b ^ 2 * (v + 3 * b) ^ (m - 1)
  let B0 : Nat := 3 * b * (v + b) ^ m
  let Bm : Nat := 3 * b * v ^ m
  let Bp : Nat := 3 * b * (v + 2 * b) ^ m
  let Cm : Nat := v * w ^ m
  let Cp : Nat := (v + 2 * b) * (v + b) ^ m
  have h2i : ((2 : Nat) : Int) = 2 := rfl
  have h3i : ((3 : Nat) : Int) = 3 := rfl
  have hMinus_eq : K3mRedMinus m a b = ((Am + Bm + Cm : Nat) : Int) := by
    unfold K3mRedMinus
    rw [hab_int, hwm]
    have ha_i : (a : Int) = (v : Int) + (b : Int) := by omega
    rw [ha_i]
    simp only [Am, Bm, Cm, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [h3i]
  have hPlus_eq : K3mRedPlus m a b = ((Ap + Bp + Cp : Nat) : Int) := by
    unfold K3mRedPlus
    have h1 : (a : Int) + 2 * (b : Int) = (v : Int) + 3 * (b : Int) := by omega
    have h2 : (a : Int) + (b : Int) = (v : Int) + 2 * (b : Int) := by omega
    have h3 : (a : Int) = (v : Int) + (b : Int) := by omega
    rw [h1, h2, h3]
    simp only [Ap, Bp, Cp, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [h2i, h3i]
  have h0_lb : ((A0 + B0 : Nat) : Int) ≤ K3mRed0 m a b := by
    unfold K3mRed0
    rw [hab_int]
    have h1 : (a : Int) + (b : Int) = (v : Int) + 2 * (b : Int) := by omega
    have h2 : (a : Int) = (v : Int) + (b : Int) := by omega
    rw [h1, h2]
    have hc0 : (0 : Int) ≤ ((v : Int) + (b : Int)) * (v : Int) ^ m :=
      Int.mul_nonneg (by omega) (Int.pow_nonneg (by omega))
    simp only [A0, B0, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
    rw [h2i, h3i]
    omega
  have hcAB : Am * Bp + Bm * Ap ≤ 2 * A0 * B0 := by
    have h_rel : v * (v + 3 * b) ≤ (v + b) * (v + 2 * b) := by
      have hL : v * (v + 3 * b) = v * v + 3 * (v * b) := by rw [Nat.mul_add]; have : v * (3 * b) = 3 * (v * b) := (by ac_rfl); rw [this]
      have hR : (v + b) * (v + 2 * b) = v * v + 3 * (v * b) + 2 * (b * b) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : v * (2 * b) = 2 * (v * b) := by ac_rfl
        have t2 : b * v = v * b := Nat.mul_comm b v
        have t3 : b * (2 * b) = 2 * (b * b) := by ac_rfl
        rw [t1, t2, t3]; omega
      rw [hL, hR]; omega
    have hpow := k3_pow_le_pow_left h_rel (m - 1)
    rw [Nat.mul_pow, Nat.mul_pow] at hpow
    have hmul := Nat.mul_le_mul_left (3 * b ^ 3 * v) hpow
    have hm1 : m = (m - 1) + 1 := by omega
    have hb3 : b ^ 2 * b = b ^ 3 := (Nat.pow_succ b 2).symm
    have hBmAp : Bm * Ap = 3 * b ^ 3 * v * (v ^ (m - 1) * (v + 3 * b) ^ (m - 1)) := by
      have hvm : v ^ m = v ^ (m - 1) * v := by conv => lhs; rw [hm1, Nat.pow_succ]
      simp only [Bm, Ap]; rw [hvm]
      calc _ = 3 * (b ^ 2 * b) * v * (v ^ (m - 1) * (v + 3 * b) ^ (m - 1)) := by ac_rfl
        _ = _ := by rw [hb3]
    have h2A0B0 : 2 * A0 * B0 = Am * Bp + 3 * b ^ 3 * v * ((v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1)) := by
      have hvb : (v + b) ^ m = (v + b) ^ (m - 1) * (v + b) := by conv => lhs; rw [hm1, Nat.pow_succ]
      have hv2b : (v + 2 * b) ^ m = (v + 2 * b) ^ (m - 1) * (v + 2 * b) := by conv => lhs; rw [hm1, Nat.pow_succ]
      simp only [A0, B0, Am, Bp]; rw [hvb, hv2b]
      have hL : 2 * (b ^ 2 * (v + 2 * b) ^ (m - 1)) * (3 * b * ((v + b) ^ (m - 1) * (v + b))) =
          3 * b ^ 3 * (v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1) * (2 * (v + b)) := by
        calc _ = 3 * (b ^ 2 * b) * (v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1) * (2 * (v + b)) := by ac_rfl
          _ = _ := by rw [hb3]
      have hR1 : b ^ 2 * (v + b) ^ (m - 1) * (3 * b * ((v + 2 * b) ^ (m - 1) * (v + 2 * b))) =
          3 * b ^ 3 * (v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1) * (v + 2 * b) := by
        calc _ = 3 * (b ^ 2 * b) * (v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1) * (v + 2 * b) := by ac_rfl
          _ = _ := by rw [hb3]
      rw [hL, hR1]
      have h2v : 2 * (v + b) = (v + 2 * b) + v := by omega
      rw [h2v, Nat.mul_add]
      have ht : 3 * b ^ 3 * (v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1) * v =
          3 * b ^ 3 * v * ((v + b) ^ (m - 1) * (v + 2 * b) ^ (m - 1)) := by ac_rfl
      rw [ht]
    rw [h2A0B0, hBmAp]
    exact Nat.add_le_add_left hmul _
  have hAmAp : 729 * (Am * Ap) ≤ 512 * A0 ^ 2 := by
    have h98 : 9 * ((v + b) * (v + 3 * b)) ≤ 8 * (v + 2 * b) ^ 2 := by
      have hL : (v + b) * (v + 3 * b) = v * v + 4 * (v * b) + 3 * (b * b) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have t1 : v * (3 * b) = 3 * (v * b) := by ac_rfl
        have t2 : b * v = v * b := Nat.mul_comm b v
        have t3 : b * (3 * b) = 3 * (b * b) := by ac_rfl
        rw [t1, t2, t3]; omega
      have hR : (v + 2 * b) ^ 2 = v * v + 4 * (v * b) + 4 * (b * b) := by
        rw [k3_nat_add_sq]
        have t1 : 2 * (v * (2 * b)) = 4 * (v * b) := by ac_rfl
        have t2 : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
        rw [t1, t2]
      rw [hL, hR]
      have hv2 : v * v ≤ b * b := Nat.mul_le_mul hv_le hv_le
      have hvb : v * b ≤ b * b := Nat.mul_le_mul_right b hv_le
      omega
    have hpow := k3_pow_le_pow_left h98 (m - 1)
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hpow
    have h729_512 : 729 * 8 ^ (m - 1) ≤ 512 * 9 ^ (m - 1) := by
      have hsplit : m - 1 = 3 + (m - 4) := by omega
      rw [hsplit, Nat.pow_add, Nat.pow_add]
      have h89 : 8 ^ (m - 4) ≤ 9 ^ (m - 4) := k3_pow_le_pow_left (by decide) (m - 4)
      have hL : 729 * (8 ^ 3 * 8 ^ (m - 4)) = (729 * 512) * 8 ^ (m - 4) := by
        have : 8 ^ 3 = 512 := rfl; rw [this, ← Nat.mul_assoc]
      have hR : 512 * (9 ^ 3 * 9 ^ (m - 4)) = (729 * 512) * 9 ^ (m - 4) := by
        have : 9 ^ 3 = 729 := rfl; rw [this, ← Nat.mul_assoc, Nat.mul_comm 512 729]
      rw [hL, hR]; exact Nat.mul_le_mul_left _ h89
    have h9pos : 0 < 9 ^ (m - 1) := Nat.pow_pos (by decide)
    have hcore : 729 * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1)) ≤
        512 * (v + 2 * b) ^ (2 * (m - 1)) := by
      apply Nat.le_of_mul_le_mul_left _ h9pos
      calc 9 ^ (m - 1) * (729 * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1)))
          = 729 * (9 ^ (m - 1) * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1))) := by ac_rfl
        _ ≤ 729 * (8 ^ (m - 1) * (v + 2 * b) ^ (2 * (m - 1))) := Nat.mul_le_mul_left 729 hpow
        _ = (729 * 8 ^ (m - 1)) * (v + 2 * b) ^ (2 * (m - 1)) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (512 * 9 ^ (m - 1)) * (v + 2 * b) ^ (2 * (m - 1)) := Nat.mul_le_mul_right _ h729_512
        _ = 9 ^ (m - 1) * (512 * (v + 2 * b) ^ (2 * (m - 1))) := by ac_rfl
    have hA0sq : A0 ^ 2 = b ^ 4 * (v + 2 * b) ^ (2 * (m - 1)) := by
      simp only [A0]; rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (m - 1) 2]
    have hb4 : b ^ 2 * b ^ 2 = b ^ 4 := (Nat.pow_add b 2 2).symm
    have hAmAp_eq : Am * Ap = b ^ 4 * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1)) := by
      simp only [Am, Ap]
      calc _ = (b ^ 2 * b ^ 2) * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1)) := by ac_rfl
        _ = _ := by rw [hb4]
    rw [hAmAp_eq, hA0sq]
    calc 729 * (b ^ 4 * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1)))
        = b ^ 4 * (729 * ((v + b) ^ (m - 1) * (v + 3 * b) ^ (m - 1))) := by ac_rfl
      _ ≤ b ^ 4 * (512 * (v + 2 * b) ^ (2 * (m - 1))) := Nat.mul_le_mul_left _ hcore
      _ = 512 * (b ^ 4 * (v + 2 * b) ^ (2 * (m - 1))) := by ac_rfl
  have hBsec : Bm * Bp + Am * Cp + Bm * Cp + Cm * Cp ≤ B0 ^ 2 := by
    have hB0sq : B0 ^ 2 = 9 * b ^ 2 * (v + b) ^ (2 * m) := by
      simp only [B0]
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm m 2]
    have hAmCp : Am * Cp ≤ 2 * (b ^ 2 * (v + b) ^ (2 * m)) := by
      have hv2 : v + 2 * b ≤ 2 * (v + b) := by omega
      have hpow : (v + b) ^ (m - 1) * (v + b) ^ m * (v + b) = (v + b) ^ (2 * m) := by
        rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
      simp only [Am, Cp]
      calc b ^ 2 * (v + b) ^ (m - 1) * ((v + 2 * b) * (v + b) ^ m)
          = b ^ 2 * ((v + b) ^ (m - 1) * (v + b) ^ m * (v + 2 * b)) := by ac_rfl
        _ ≤ b ^ 2 * ((v + b) ^ (m - 1) * (v + b) ^ m * (2 * (v + b))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv2)
        _ = 2 * (b ^ 2 * ((v + b) ^ (m - 1) * (v + b) ^ m * (v + b))) := by ac_rfl
        _ = 2 * (b ^ 2 * (v + b) ^ (2 * m)) := by rw [hpow]
    have hBmBp : 256 * (Bm * Bp) ≤ 729 * (b ^ 2 * (v + b) ^ (2 * m)) := by
      have h43 : 4 * (v * (v + 2 * b)) ≤ 3 * (v + b) ^ 2 := by
        rw [k3_nat_add_sq, Nat.mul_add]
        have t1 : v * (2 * b) = 2 * (v * b) := by ac_rfl
        rw [t1]
        have hv2 : v * v ≤ b * b := Nat.mul_le_mul hv_le hv_le
        have hvb : v * b ≤ b * b := Nat.mul_le_mul_right b hv_le
        omega
      have hpow := k3_pow_le_pow_left h43 m
      rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hpow
      have h256_81 : 256 * 3 ^ m ≤ 81 * 4 ^ m := by
        have hsplit : m = 4 + (m - 4) := by omega
        rw [hsplit, Nat.pow_add, Nat.pow_add]
        have h34 : 3 ^ (m - 4) ≤ 4 ^ (m - 4) := k3_pow_le_pow_left (by decide) (m - 4)
        have hL : 256 * (3 ^ 4 * 3 ^ (m - 4)) = (256 * 81) * 3 ^ (m - 4) := by
          have : 3 ^ 4 = 81 := rfl; rw [this, ← Nat.mul_assoc]
        have hR : 81 * (4 ^ 4 * 4 ^ (m - 4)) = (256 * 81) * 4 ^ (m - 4) := by
          have : 4 ^ 4 = 256 := rfl; rw [this, ← Nat.mul_assoc, Nat.mul_comm 81 256]
        rw [hL, hR]; exact Nat.mul_le_mul_left _ h34
      have h4pos : 0 < 4 ^ m := Nat.pow_pos (by decide)
      have hcore : 256 * (v ^ m * (v + 2 * b) ^ m) ≤ 81 * (v + b) ^ (2 * m) := by
        apply Nat.le_of_mul_le_mul_left _ h4pos
        calc 4 ^ m * (256 * (v ^ m * (v + 2 * b) ^ m))
            = 256 * (4 ^ m * (v ^ m * (v + 2 * b) ^ m)) := by ac_rfl
          _ ≤ 256 * (3 ^ m * (v + b) ^ (2 * m)) := Nat.mul_le_mul_left 256 hpow
          _ = (256 * 3 ^ m) * (v + b) ^ (2 * m) := (Nat.mul_assoc _ _ _).symm
          _ ≤ (81 * 4 ^ m) * (v + b) ^ (2 * m) := Nat.mul_le_mul_right _ h256_81
          _ = 4 ^ m * (81 * (v + b) ^ (2 * m)) := by ac_rfl
      have hBmBp_eq : Bm * Bp = 9 * b ^ 2 * (v ^ m * (v + 2 * b) ^ m) := by
        simp only [Bm, Bp]
        calc 3 * b * v ^ m * (3 * b * (v + 2 * b) ^ m)
            = (3 * 3) * (b * b) * (v ^ m * (v + 2 * b) ^ m) := by ac_rfl
          _ = 9 * (b * b) * (v ^ m * (v + 2 * b) ^ m) := rfl
          _ = 9 * b ^ 2 * (v ^ m * (v + 2 * b) ^ m) := by rw [← Nat.pow_two]
      rw [hBmBp_eq]
      calc 256 * (9 * b ^ 2 * (v ^ m * (v + 2 * b) ^ m))
          = 9 * b ^ 2 * (256 * (v ^ m * (v + 2 * b) ^ m)) := by ac_rfl
        _ ≤ 9 * b ^ 2 * (81 * (v + b) ^ (2 * m)) := Nat.mul_le_mul_left _ hcore
        _ = (9 * 81) * (b ^ 2 * (v + b) ^ (2 * m)) := by ac_rfl
        _ = 729 * (b ^ 2 * (v + b) ^ (2 * m)) := rfl
    have hBmCp : 16 * (Bm * Cp) ≤ 9 * (b ^ 2 * (v + b) ^ (2 * m)) := by
      have h2v : 2 * v ≤ v + b := by omega
      have hpow := k3_pow_le_pow_left h2v m
      rw [Nat.mul_pow] at hpow
      have h16 : 16 ≤ 2 ^ m := k3_pow_mono_exp_ge1 (x := 2) (by decide) hm4
      have h16v : 16 * v ^ m ≤ (v + b) ^ m := Nat.le_trans (Nat.mul_le_mul_right _ h16) hpow
      have hv3 : v + 2 * b ≤ 3 * b := by omega
      have h2m : (v + b) ^ m * (v + b) ^ m = (v + b) ^ (2 * m) := by
        rw [← Nat.pow_add]; have : m + m = 2 * m := (by omega); rw [this]
      simp only [Bm, Cp]
      calc 16 * (3 * b * v ^ m * ((v + 2 * b) * (v + b) ^ m))
          = 3 * b * (v + 2 * b) * ((16 * v ^ m) * (v + b) ^ m) := by ac_rfl
        _ ≤ 3 * b * (3 * b) * ((v + b) ^ m * (v + b) ^ m) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hv3) (Nat.mul_le_mul_right _ h16v)
        _ = (3 * 3) * ((b * b) * (v + b) ^ (2 * m)) := by rw [h2m]; ac_rfl
        _ = 9 * ((b * b) * (v + b) ^ (2 * m)) := rfl
        _ = 9 * (b ^ 2 * (v + b) ^ (2 * m)) := by rw [← Nat.pow_two]
    have hCmCp : 4 * (Cm * Cp) ≤ 3 * (b ^ 2 * (v + b) ^ (2 * m)) := by
      have h4vw : 4 * (v * w) ≤ b ^ 2 := by
        rw [hbw]; exact nat_four_prod_le_sq v w
      have hw_pow : w ^ (m - 1) ≤ (v + b) ^ (m - 1) := k3_pow_le_pow_left (by omega) (m - 1)
      have hv3 : v + 2 * b ≤ 3 * (v + b) := by omega
      have hwm1 : v * w ^ m = (v * w) * w ^ (m - 1) := by
        have hm1 : m = (m - 1) + 1 := by omega
        conv => lhs; rw [hm1, Nat.pow_succ]
        ac_rfl
      have h2m : (v + b) ^ (m - 1) * (v + b) * (v + b) ^ m = (v + b) ^ (2 * m) := by
        rw [← Nat.pow_succ, ← Nat.pow_add]; have : (m - 1) + 1 + m = 2 * m := (by omega); rw [this]
      simp only [Cm, Cp]; rw [hwm1]
      calc 4 * (v * w * w ^ (m - 1) * ((v + 2 * b) * (v + b) ^ m))
          = (4 * (v * w)) * (w ^ (m - 1) * (v + 2 * b)) * (v + b) ^ m := by ac_rfl
        _ ≤ b ^ 2 * ((v + b) ^ (m - 1) * (3 * (v + b))) * (v + b) ^ m :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h4vw (Nat.mul_le_mul hw_pow hv3))
        _ = 3 * (b ^ 2 * ((v + b) ^ (m - 1) * (v + b) * (v + b) ^ m)) := by ac_rfl
        _ = 3 * (b ^ 2 * (v + b) ^ (2 * m)) := by rw [h2m]
    have hB0_re : B0 ^ 2 = 9 * (b ^ 2 * (v + b) ^ (2 * m)) := by rw [hB0sq]; ac_rfl
    rw [hB0_re]; omega
  have hCmAp : 256 * (Cm * Ap) ≤ 27 * A0 ^ 2 := by
    have h4vw : 4 * (v * w) ≤ b ^ 2 := by rw [hbw]; exact nat_four_prod_le_sq v w
    have h43 : 4 * (w * (v + 3 * b)) ≤ 3 * (v + 2 * b) ^ 2 := by
      have hL : w * (v + 3 * b) = w * v + 3 * (w * b) := by
        rw [Nat.mul_add]; have : w * (3 * b) = 3 * (w * b) := (by ac_rfl); rw [this]
      have hR : (v + 2 * b) ^ 2 = v * v + 4 * (v * b) + 4 * (b * b) := by
        rw [k3_nat_add_sq]
        have t1 : 2 * (v * (2 * b)) = 4 * (v * b) := by ac_rfl
        have t2 : 2 * b * (2 * b) = 4 * (b * b) := by ac_rfl
        rw [t1, t2]
      rw [hL, hR]
      have hw_le : w ≤ b := by omega
      have hwb : w * b ≤ b * b := Nat.mul_le_mul_right b hw_le
      have hwv : w * v ≤ v * b := by
        have : b * v = v * b := Nat.mul_comm b v
        rw [← this]; exact Nat.mul_le_mul_right v hw_le
      omega
    have hpow := k3_pow_le_pow_left h43 (m - 1)
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hpow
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
    have hcore : 64 * (w ^ (m - 1) * (v + 3 * b) ^ (m - 1)) ≤ 27 * (v + 2 * b) ^ (2 * (m - 1)) := by
      apply Nat.le_of_mul_le_mul_left _ h4pos
      calc 4 ^ (m - 1) * (64 * (w ^ (m - 1) * (v + 3 * b) ^ (m - 1)))
          = 64 * (4 ^ (m - 1) * (w ^ (m - 1) * (v + 3 * b) ^ (m - 1))) := by ac_rfl
        _ ≤ 64 * (3 ^ (m - 1) * (v + 2 * b) ^ (2 * (m - 1))) := Nat.mul_le_mul_left 64 hpow
        _ = (64 * 3 ^ (m - 1)) * (v + 2 * b) ^ (2 * (m - 1)) := (Nat.mul_assoc _ _ _).symm
        _ ≤ (27 * 4 ^ (m - 1)) * (v + 2 * b) ^ (2 * (m - 1)) := Nat.mul_le_mul_right _ h64_27
        _ = 4 ^ (m - 1) * (27 * (v + 2 * b) ^ (2 * (m - 1))) := by ac_rfl
    have hA0sq : A0 ^ 2 = b ^ 4 * (v + 2 * b) ^ (2 * (m - 1)) := by
      simp only [A0]; rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (m - 1) 2]
    have hwm1 : v * w ^ m = (v * w) * w ^ (m - 1) := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv => lhs; rw [hm1, Nat.pow_succ]
      ac_rfl
    have hb4 : b ^ 2 * b ^ 2 = b ^ 4 := (Nat.pow_add b 2 2).symm
    simp only [Cm, Ap]; rw [hwm1, hA0sq]
    calc 256 * (v * w * w ^ (m - 1) * (b ^ 2 * (v + 3 * b) ^ (m - 1)))
        = (4 * 64) * (v * w * w ^ (m - 1) * (b ^ 2 * (v + 3 * b) ^ (m - 1))) := rfl
      _ = b ^ 2 * ((4 * (v * w)) * (64 * (w ^ (m - 1) * (v + 3 * b) ^ (m - 1)))) := by ac_rfl
      _ ≤ b ^ 2 * (b ^ 2 * (27 * (v + 2 * b) ^ (2 * (m - 1)))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul h4vw hcore)
      _ = 27 * ((b ^ 2 * b ^ 2) * (v + 2 * b) ^ (2 * (m - 1))) := by ac_rfl
      _ = 27 * (b ^ 4 * (v + 2 * b) ^ (2 * (m - 1))) := by rw [hb4]
  have hCmBp : 1024 * (Cm * Bp) ≤ 81 * A0 ^ 2 := by
    have h256vw3 : 256 * (v * w ^ 3) ≤ 27 * b ^ 4 := by
      have h_int : ((256 * (v * w ^ 3) : Nat) : Int) ≤ ((27 * b ^ 4 : Nat) : Int) := by
        have hw_i : (w : Int) = (b : Int) - (v : Int) := by omega
        have hgen : ∀ x y : Int, 27 * y ^ 4 - 256 * x * (y - x) ^ 3 =
            (4 * x - y) ^ 2 * ((4 * x - 5 * y) ^ 2 + 2 * y ^ 2) := by
          intro x y
          have hx2 : x * x = x ^ 2 := (k3_int_pow_two x).symm
          -- Direct polynomial expansion over Int via monomials x^4, x^3*y, x^2*y^2, x*y^3, y^4
          have hL : 27 * y ^ 4 - 256 * x * (y - x) ^ 3 =
              256 * (x * x * x * x) - 768 * (x * x * x * y) + 768 * (x * x * y * y) -
              256 * (x * y * y * y) + 27 * (y * y * y * y) := by
            simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_sub, Int.sub_mul]
            have t1 : x * y * x = x * x * y := by ac_rfl
            have t2 : y * x = x * y := Int.mul_comm y x
            have t3 : x * (x * y) = x * x * y := by ac_rfl
            have t4 : y * (x * y) = x * y * y := by ac_rfl
            have t5 : x * (y * y) = x * y * y := by ac_rfl
            have t6 : x * (x * (x * y)) = x * x * x * y := by ac_rfl
            have t7 : x * (x * (y * y)) = x * x * y * y := by ac_rfl
            have t8 : x * (y * (y * y)) = x * y * y * y := by ac_rfl
            have t9 : y * y * x = x * y * y := by ac_rfl
            have t10 : x * y * y * x = x * x * y * y := by ac_rfl
            have t11 : y * y * y * x = x * y * y * y := by ac_rfl
            have t12 : x * (x * y * y) = x * x * y * y := by ac_rfl
            have t13 : x * (y * y * y) = x * y * y * y := by ac_rfl
            have t14 : x * (x * x * y) = x * x * x * y := by ac_rfl
            have t15 : x * (x * x * x) = x * x * x * x := by ac_rfl
            have t16 : 256 * x * (y * y * y) = 256 * (x * y * y * y) := by ac_rfl
            have t17 : 256 * x * (y * y * x) = 256 * (x * x * y * y) := by ac_rfl
            have t18 : 256 * x * (y * x * y) = 256 * (x * x * y * y) := by ac_rfl
            have t19 : 256 * x * (y * x * x) = 256 * (x * x * x * y) := by ac_rfl
            have t20 : 256 * x * (x * y * y) = 256 * (x * x * y * y) := by ac_rfl
            have t21 : 256 * x * (x * y * x) = 256 * (x * x * x * y) := by ac_rfl
            have t22 : 256 * x * (x * x * y) = 256 * (x * x * x * y) := by ac_rfl
            have t23 : 256 * x * (x * x * x) = 256 * (x * x * x * x) := by ac_rfl
            rw [t16, t17, t18, t19, t20, t21, t22, t23]
            have t24 : 27 * (y * y * y * y) = 27 * (y * y * y * y) := rfl
            omega
          have hR : (4 * x - y) ^ 2 * ((4 * x - 5 * y) ^ 2 + 2 * y ^ 2) =
              256 * (x * x * x * x) - 768 * (x * x * x * y) + 768 * (x * x * y * y) -
              256 * (x * y * y * y) + 27 * (y * y * y * y) := by
            have ha : (4 * x - y) ^ 2 = 16 * (x * x) - 8 * (x * y) + y * y := by
              rw [k3_int_pow_two, Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have s1 : 4 * x * (4 * x) = 16 * (x * x) := by ac_rfl
              have s2 : 4 * x * y = 4 * (x * y) := by ac_rfl
              have s3 : y * (4 * x) = 4 * (x * y) := by ac_rfl
              rw [s1, s2, s3]; omega
            have hb_exp : (4 * x - 5 * y) ^ 2 + 2 * y ^ 2 =
                16 * (x * x) - 40 * (x * y) + 27 * (y * y) := by
              rw [k3_int_pow_two, k3_int_pow_two, Int.sub_mul, Int.mul_sub, Int.mul_sub]
              have s1 : 4 * x * (4 * x) = 16 * (x * x) := by ac_rfl
              have s2 : 4 * x * (5 * y) = 20 * (x * y) := by ac_rfl
              have s3 : 5 * y * (4 * x) = 20 * (x * y) := by ac_rfl
              have s4 : 5 * y * (5 * y) = 25 * (y * y) := by ac_rfl
              rw [s1, s2, s3, s4]; omega
            rw [ha, hb_exp]
            simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]
            have r1 : 16 * (x * x) * (16 * (x * x)) = 256 * (x * x * x * x) := by ac_rfl
            have r2 : 16 * (x * x) * (40 * (x * y)) = 640 * (x * x * x * y) := by ac_rfl
            have r3 : 16 * (x * x) * (27 * (y * y)) = 432 * (x * x * y * y) := by ac_rfl
            have r4 : 8 * (x * y) * (16 * (x * x)) = 128 * (x * x * x * y) := by ac_rfl
            have r5 : 8 * (x * y) * (40 * (x * y)) = 320 * (x * x * y * y) := by ac_rfl
            have r6 : 8 * (x * y) * (27 * (y * y)) = 216 * (x * y * y * y) := by ac_rfl
            have r7 : y * y * (16 * (x * x)) = 16 * (x * x * y * y) := by ac_rfl
            have r8 : y * y * (40 * (x * y)) = 40 * (x * y * y * y) := by ac_rfl
            have r9 : y * y * (27 * (y * y)) = 27 * (y * y * y * y) := by ac_rfl
            rw [r1, r2, r3, r4, r5, r6, r7, r8, r9]; omega
          rw [hL, hR]
        have hid := hgen v b
        have hnn : (0 : Int) ≤ (4 * (v : Int) - (b : Int)) ^ 2 *
            ((4 * (v : Int) - 5 * (b : Int)) ^ 2 + 2 * (b : Int) ^ 2) := by
          have hs1 := k3_int_sq_nonneg (4 * (v : Int) - (b : Int))
          have hs2 := k3_int_sq_nonneg (4 * (v : Int) - 5 * (b : Int))
          have hs3 : (0 : Int) ≤ 2 * (b : Int) ^ 2 := Int.mul_nonneg (by decide) (k3_int_sq_nonneg _)
          exact Int.mul_nonneg hs1 (by omega)
        simp only [Int.natCast_mul, Int.natCast_pow]
        have h256 : ((256 : Nat) : Int) = 256 := rfl
        have h27 : ((27 : Nat) : Int) = 27 := rfl
        rw [h256, h27, hw_i]
        have hmul_assoc : 256 * ((v : Int) * ((b : Int) - (v : Int)) ^ 3) =
            256 * (v : Int) * ((b : Int) - (v : Int)) ^ 3 := (Int.mul_assoc _ _ _).symm
        rw [hmul_assoc]
        omega
      exact Int.ofNat_le.mp h_int
    have h2w : 2 * w ≤ v + 2 * b := by omega
    have hw_pow := k3_pow_le_pow_left h2w (m - 3)
    rw [Nat.mul_pow] at hw_pow
    have h2le : 2 ≤ 2 ^ (m - 3) := k3_pow_mono_exp_ge1 (x := 2) (by decide) (show 1 ≤ m - 3 by omega)
    have h2w_pow : 2 * w ^ (m - 3) ≤ (v + 2 * b) ^ (m - 3) :=
      Nat.le_trans (Nat.mul_le_mul_right _ h2le) hw_pow
    have h2b_le : 2 * b ≤ v + 2 * b := Nat.le_add_left _ _
    have hwm3 : w ^ m = w ^ 3 * w ^ (m - 3) := by
      rw [← Nat.pow_add]; have : 3 + (m - 3) = m := (by omega); rw [this]
    have hpow_comb : (v + 2 * b) ^ (m - 3) * (v + 2 * b) ^ m * (v + 2 * b) =
        (v + 2 * b) ^ (2 * (m - 1)) := by
      rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega
    have hA0sq : A0 ^ 2 = b ^ 4 * (v + 2 * b) ^ (2 * (m - 1)) := by
      simp only [A0]; rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (m - 1) 2]
    simp only [Cm, Bp]; rw [hwm3, hA0sq]
    calc 1024 * (v * (w ^ 3 * w ^ (m - 3)) * (3 * b * (v + 2 * b) ^ m))
        = (256 * 2 * 2) * (v * (w ^ 3 * w ^ (m - 3)) * (3 * b * (v + 2 * b) ^ m)) := rfl
      _ = 3 * (256 * (v * w ^ 3)) * ((2 * w ^ (m - 3)) * (v + 2 * b) ^ m * (2 * b)) := by ac_rfl
      _ ≤ 3 * (27 * b ^ 4) * ((v + 2 * b) ^ (m - 3) * (v + 2 * b) ^ m * (v + 2 * b)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 h256vw3)
              (Nat.mul_le_mul (Nat.mul_le_mul_right _ h2w_pow) h2b_le)
      _ = (3 * 27) * (b ^ 4 * ((v + 2 * b) ^ (m - 3) * (v + 2 * b) ^ m * (v + 2 * b))) := by ac_rfl
      _ = 81 * (b ^ 4 * ((v + 2 * b) ^ (m - 3) * (v + 2 * b) ^ m * (v + 2 * b))) := rfl
      _ = 81 * (b ^ 4 * (v + 2 * b) ^ (2 * (m - 1))) := by rw [hpow_comb]
  have hA0_pos : 0 < A0 ^ 2 := by
    simp only [A0]
    exact Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (n := 2) hb) (Nat.pow_pos (by omega)))
  have hA_total : Am * Ap + Cm * Ap + Cm * Bp < A0 ^ 2 := by omega
  have hmain_nat : (Am + Bm + Cm) * (Ap + Bp + Cp) < (A0 + B0) ^ 2 := by
    have hL : (Am + Bm + Cm) * (Ap + Bp + Cp) =
        (Am * Ap + Cm * Ap + Cm * Bp) + (Am * Bp + Bm * Ap) +
        (Bm * Bp + Am * Cp + Bm * Cp + Cm * Cp) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hR : (A0 + B0) ^ 2 = A0 ^ 2 + 2 * A0 * B0 + B0 ^ 2 := by
      rw [k3_nat_add_sq, ← Nat.pow_two, ← Nat.pow_two, ← Nat.mul_assoc]
    rw [hL, hR]; omega
  rw [hMinus_eq, hPlus_eq]
  have hmain_int : ((Am + Bm + Cm : Nat) : Int) * ((Ap + Bp + Cp : Nat) : Int) <
      ((A0 + B0 : Nat) : Int) ^ 2 := by
    have hm := Int.ofNat_lt.mpr hmain_nat
    simp only [Int.natCast_mul, Int.natCast_pow] at hm ⊢
    exact hm
  have h0_pos : (0 : Int) < K3mRed0 m a b := by
    have hAB_pos : (0 : Int) < ((A0 + B0 : Nat) : Int) := by
      have : 0 < A0 := Nat.mul_pos (Nat.pow_pos (n := 2) hb) (Nat.pow_pos (by omega))
      omega
    exact Int.lt_of_lt_of_le hAB_pos h0_lb
  have hsq : ((A0 + B0 : Nat) : Int) ^ 2 ≤ K3mRed0 m a b ^ 2 := by
    rw [k3_int_pow_two, k3_int_pow_two]
    exact Int.mul_le_mul h0_lb h0_lb (Int.natCast_nonneg _) (Int.le_of_lt h0_pos)
  exact Int.lt_of_lt_of_le hmain_int hsq
