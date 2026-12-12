-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.opial_2end_sharp_midpoint_theorem
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T13:44:13.409988+00:00
-- url     : https://prove2.me/submissions/100613bc-e6ba-4d2b-81d5-ffbe61ba3038

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
import Theorems.hex_d6.hex_82.Thm_HardyCarlemanHilbertOpial_am_gm_int_split
import Theorems.hex_85.hex_6e.Thm_HardyCarlemanHilbertOpial_cauchy_subset_sum1
import Theorems.hex_28.hex_14.Thm_HardyCarlemanHilbertOpial_falling_variation_domination
import Theorems.hex_c8.hex_e2.Thm_HardyCarlemanHilbertOpial_floor_ceil_prod_identity
import Theorems.hex_b9.hex_5e.Thm_HardyCarlemanHilbertOpial_opial_2end_sign_flip_reduction
import Theorems.hex_27.hex_ba.Thm_HardyCarlemanHilbertOpial_pos_neg_decomposition
import Theorems.hex_93.hex_c4.Thm_HardyCarlemanHilbertOpial_rising_variation_domination
import Theorems.hex_01.hex_bb.Thm_HardyCarlemanHilbertOpial_sq_nonneg_int
import Theorems.hex_00.hex_a6.Thm_HardyCarlemanHilbertOpial_sum1_abs_inc_split
import Theorems.hex_e8.hex_23.Thm_HardyCarlemanHilbertOpial_sum1_le
import Theorems.hex_7d.hex_5c.Thm_HardyCarlemanHilbertOpial_sum1_lin_comb
import Theorems.hex_41.hex_6d.Thm_HardyCarlemanHilbertOpial_sum1_nonneg
import Theorems.hex_41.hex_d8.Thm_HardyCarlemanHilbertOpial_sum1_rising_falling_count
import Theorems.hex_ce.hex_9f.Thm_HardyCarlemanHilbertOpial_sum1_sq_inc_split

open HardyCarlemanHilbertOpial

theorem solution (x : Nat → Int) (N : Nat) (hN : 2 ≤ N)
    (hx0 : x 0 = 0) (hxN : x N = 0) :
    (N : Int) * sum1 (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
        * ((x k - x (k - 1)).natAbs : Int)) N
      ≤ 2 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
          * sum1 (fun k => (x k - x (k - 1)) ^ 2) N := by
  let num : Int := 2 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int)
  let den : Int := (N : Int)
  have hden : 0 < den := by omega
  have hprod := floor_ceil_prod_identity N
  have hnum_eq : 2 * num = if (N : Int) % 2 = 0 then (N : Int) ^ 2 else (N : Int) ^ 2 - 1 := by
    have h2 : 2 * num = 4 * ((N / 2 : Nat) : Int) * (((N + 1) / 2 : Nat) : Int) := by
      dsimp only [num]; grind
    rw [h2, hprod]
  have hC : den ≤ num := by
    by_cases h2 : N = 2
    · subst h2; decide
    · have h3 : 3 ≤ (N : Int) := by omega
      have hmul : 3 * (N : Int) ≤ (N : Int) * (N : Int) :=
        Int.mul_le_mul_of_nonneg_right h3 (by omega)
      have hsq : (N : Int) ^ 2 = (N : Int) * (N : Int) := by grind
      split at hnum_eq <;> omega
  -- Step 1: Sign-flip reduction x -> y = |x| via Theorem 25
  let y : Nat → Int := fun k => ((x k).natAbs : Int)
  have hy0 : y 0 = 0 := by simp [y, hx0]
  have hyN : y N = 0 := by simp [y, hxN]
  have hstep1 :
      num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N
        - den * sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
      ≤ num * sum1 (fun k => (x k - x (k - 1)) ^ 2) N
        - den * sum1 (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
              * ((x k - x (k - 1)).natAbs : Int)) N := by
    have hle := sum1_le N (fun k _ _ =>
      opial_2end_sign_flip_reduction num den (x (k - 1)) (x k) hden hC)
    have hL := sum1_lin_comb num den
      (fun k => (y k - y (k - 1)) ^ 2)
      (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
    have hR := sum1_lin_comb num den
      (fun k => (x k - x (k - 1)) ^ 2)
      (fun k => (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
        * ((x k - x (k - 1)).natAbs : Int)) N
    have hrewL : sum1 (fun k => num * (y k - y (k - 1)) ^ 2
        - den * (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
        = sum1 (fun k => num * (y k - y (k - 1)) ^ 2
        - den * ((y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int))) N := by
      congr 1; funext k; grind
    have hrewR : sum1 (fun k => num * (x k - x (k - 1)) ^ 2
        - den * (((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
              * ((x k - x (k - 1)).natAbs : Int)) N
        = sum1 (fun k => num * (x k - x (k - 1)) ^ 2
        - den * ((((x (k - 1)).natAbs : Int) + ((x k).natAbs : Int))
              * ((x k - x (k - 1)).natAbs : Int))) N := by
      congr 1; funext k; grind
    change sum1 (fun k => num * (y k - y (k - 1)) ^ 2
        - den * (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N ≤ _ at hle
    rw [hrewL, hrewR, hL, hR] at hle
    exact hle
  -- Step 2: Rising/falling partition on y with y 0 = y N = 0 => P = Q
  have hPQ : sum1 (posInc y) N = sum1 (negInc y) N := by
    have hd := pos_neg_decomposition y hy0 N
    rw [hyN] at hd; omega
  let P : Int := sum1 (posInc y) N
  let a : Int := sum1 (isRising y) N
  let b : Int := sum1 (isFalling y) N
  have hab_sum : a + b = (N : Int) := sum1_rising_falling_count y N
  -- Step 3: Exact rising + falling variation domination => LHS_y <= 2 * P^2
  have hvar : sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N ≤ 2 * P ^ 2 := by
    have hsplit := sum1_abs_inc_split y N
    have hr := rising_variation_domination y hy0 N
    have hf := falling_variation_domination y N hyN
    rw [← hPQ] at hf
    change sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
      ≤ 2 * (sum1 (posInc y) N) ^ 2
    omega
  -- Step 4: Exact Cauchy-Schwarz on rising set A (size a) and falling set B (size b)
  have hCS_A : P ^ 2 ≤ a * sum1 (fun k => posInc y k ^ 2) N :=
    cauchy_subset_sum1 (isRising y) (posInc y)
      (fun k _ => by unfold isRising; split <;> simp)
      (fun k _ h => by
        unfold isRising at h; unfold posInc
        split at h <;> split <;> omega) N
  have hCS_B : P ^ 2 ≤ b * sum1 (fun k => negInc y k ^ 2) N := by
    change (sum1 (posInc y) N) ^ 2 ≤ b * sum1 (fun k => negInc y k ^ 2) N
    rw [hPQ]
    exact cauchy_subset_sum1 (isFalling y) (negInc y)
      (fun k _ => by unfold isFalling; split <;> simp)
      (fun k _ h => by
        unfold isFalling at h; unfold negInc
        split at h <;> split <;> omega) N
  have hsq_split := sum1_sq_inc_split y N
  have ha_nn : 0 ≤ a := sum1_nonneg (fun k _ => by unfold isRising; split <;> omega) N
  have hb_nn : 0 ≤ b := sum1_nonneg (fun k _ => by unfold isFalling; split <;> omega) N
  have hcomb_CS : (N : Int) * P ^ 2 ≤ a * b * sum1 (fun k => (y k - y (k - 1)) ^ 2) N := by
    have h1 := Int.mul_le_mul_of_nonneg_left hCS_A hb_nn
    have h2 := Int.mul_le_mul_of_nonneg_left hCS_B ha_nn
    rw [hsq_split, ← hab_sum]
    grind
  -- Step 5: Combinatorial balance 2 * a * b <= num
  have hbal : 2 * a * b ≤ num := by
    have ham := am_gm_int_split a b (N : Int) hab_sum
    have h4 : 2 * (2 * a * b) = 4 * a * b := by grind
    omega
  have hE_nn : 0 ≤ sum1 (fun k => (y k - y (k - 1)) ^ 2) N :=
    sum1_nonneg (fun k _ => sq_nonneg_int _) N
  have hbound_y : (N : Int) * (2 * P ^ 2) ≤ num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N := by
    have h1 : 2 * ((N : Int) * P ^ 2) ≤ 2 * (a * b * sum1 (fun k => (y k - y (k - 1)) ^ 2) N) := by omega
    have h2 : (2 * a * b) * sum1 (fun k => (y k - y (k - 1)) ^ 2) N
        ≤ num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N :=
      Int.mul_le_mul_of_nonneg_right hbal hE_nn
    grind
  have hvar_N : (N : Int) * sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N
      ≤ (N : Int) * (2 * P ^ 2) :=
    Int.mul_le_mul_of_nonneg_left hvar (by omega)
  have hy_ok : 0 ≤ num * sum1 (fun k => (y k - y (k - 1)) ^ 2) N
      - den * sum1 (fun k => (y (k - 1) + y k) * ((y k - y (k - 1)).natAbs : Int)) N := by
    dsimp only [den]; omega
  dsimp only [num, den] at hstep1 hy_ok
  omega
